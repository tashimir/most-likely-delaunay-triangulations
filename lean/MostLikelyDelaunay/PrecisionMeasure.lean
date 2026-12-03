-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PrecisionSite

namespace MostLikelyDelaunay.PrecisionMeasure
open WordMachine GraphScan QueryWriter QueryDigits
open TMRegisterScan (record)
open CompileUnary (tally)
open CompilePair PrecisionWords CompileLists FaceCost
open CompileRowBits (point)
open GridCurves

private def dropOne : Pass 1 where
  move q b:=(1,if q=0 then none else some b)
  finish _:=none

private theorem rest (x : Word) : scan dropOne 1 x=x := by
  induction x with
  | nil=>rfl
  | cons b xs ih=>exact congrArg (b :: ·) ih

private def countBits : Pass 0 where
  move _ _:=(0,some true)
  finish _:=none

private theorem size (x : Word) : scan countBits 0 x=tally x.length := by
  induction x with
  | nil=>rfl
  | cons b xs ih=>exact congrArg (true :: ·) ih

private def fraction := GraphScan.machine dropOne
private def magnitude (num : Bool) := if num then get true fraction else get true (get false fraction)
private def bitLen (num : Bool) := Compose.machine (magnitude num) (GraphScan.machine countBits)

private theorem fields (q : ℚ) : (execute fraction (signedInput q) []).val=
    pairWord (binary q.num.natAbs) (record (binary q.den)) := by
  rw [fraction,execute_scan]
  exact rest _

private theorem nums (b : Bool) (q : ℚ) : (execute (bitLen b) (signedInput q) []).val=
    tally ((if b then q.num.natAbs else q.den).log2+1) := by
  rw [bitLen,Compose.exact_result]
  have den : (execute (get false fraction) (signedInput q) []).val=pairWord (binary q.den) [] := by
    rw [get_ok _ _ _ _ _ (fields q)];simp [pairWord]
  cases b <;> simp only [magnitude,Bool.false_eq_true,ite_false,ite_true,
    get_ok _ _ _ _ _ (fields q),get_ok _ _ _ _ _ den,execute_scan,size,binary,List.length_map,List.length_range]

def rational := CompileFirst.binary (bitLen true) (bitLen false) CompileFirst.maxMachine

theorem rational_ok (q : ℚ) : (execute rational (signedInput q) []).val=tally (width q) := by
  rw [rational,CompileFirst.run_binary,nums,nums,CompileFirst.max_ok]
  change tally (max (q.num.natAbs.log2+1) (q.den.log2+1))=tally ((max q.num.natAbs q.den).log2+1)
  rcases le_total q.num.natAbs q.den with h|h
  · have hl : q.num.natAbs.log2≤q.den.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_monotone (b:=2) h
    rw [max_eq_right h,max_eq_right (Nat.add_le_add_right hl 1)]
  · have hl : q.den.log2≤q.num.natAbs.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_monotone (b:=2) h
    rw [max_eq_left h,max_eq_left (Nat.add_le_add_right hl 1)]

private def coordinate (b : Bool) := Compose.machine (GraphScan.machine (project b)) rational
private def pointContribution := cat (cat (coordinate true) (coordinate false)) (EmptyMachine.fixed (tally 2))

private theorem add (n m : ℕ) : tally n++tally m=tally (n+m) := (List.replicate_add ..).symm

theorem point_contribution (p : Point) : (execute pointContribution (point p) []).val=tally (width p+1) := by
  rw [pointContribution,cat_ok,cat_ok,EmptyMachine.fixed_ok,coordinate,coordinate,Compose.exact_result,
    Compose.exact_result,point,CompileStructural.prod,project_ok,project_ok]
  change (execute rational (signedInput p.1) []).val++(execute rational (signedInput p.2) []).val++tally 2=_
  rw [rational_ok,rational_ok,add,add];rfl

def action := Compose.machine (GraphScan.machine (project false)) pointContribution

theorem action_ok (_env : Unit) (p : Point) : (execute action (pairWord [] (point p)) []).val=tally (width p+1) := by
  rw [action,Compose.exact_result,project_ok];exact point_contribution _

private def merge : Pass 1 where
  move q b := if q=0 then (if b then 1 else 0,none) else (0,some b)
  finish _ := some true

private theorem one (x tail : Word) : scan merge 0 (record x++tail)=x++scan merge 0 tail := by
  induction x with
  | nil => rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

def total := GraphScan.machine merge

theorem total_ok (ps : List Point) :
    (execute total (pack tally (ps.map (fun p=>width p+1))) []).val=tally (width ps) := by
  rw [total,execute_scan]
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    change scan _ 0 (record (tally (width p+1))++pack tally (ps.map (fun y=>width y+1)))=_
    rw [one,ih,add];rfl

end MostLikelyDelaunay.PrecisionMeasure
