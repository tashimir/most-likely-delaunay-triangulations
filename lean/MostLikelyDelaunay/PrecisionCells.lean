-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PrecisionHeader

namespace MostLikelyDelaunay.PrecisionCells
open WordMachine FaceCost QueryWriter CompilePair CompileStructural CompileLists
open PrecisionWords ShapeData RepeatedMachine
open CompileUnary (tally)
open CompileRowBits (point)
open Fold (side halves)
open BarOutline (Grid)
open scoped ParamArithmetic

def grid : Encoding Grid := prod (fun z : ℤ=>signedInput z) (fun z : ℤ=>signedInput z)
def named : Encoding Named := prod QueryDigits.binary (prod grid (pack grid))
def shape : Encoding Shape := prod (pack named) (pack grid)
def scale : Encoding (ℚ×ℚ×ℚ) := prod signedInput (prod signedInput signedInput)
def forest (sh : Shape) (ls : List (ℚ×ℚ×ℚ)) := pairWord (shape sh) (pack scale ls)

private def dropTag := CompileMap.machine (project false)
private def lists := Compose.machine dropTag dropTag
private def roads := Compose.machine lists (GraphScan.machine (unpackPass false))

private theorem snd_scan (a b : Word) : GraphScan.scan (project false) 0 (pairWord a b)=b :=
  (GraphScan.execute_scan _ _ []).symm.trans (project_ok false a b)

theorem roads_ok (xs : List Named) : (execute roads (pack named xs) []).val=pack grid (xs.flatMap (fun r=>r.2.2)) := by
  have a (p : Named) : GraphScan.scan (project false) 0 (named p)=(prod grid (pack grid)) p.2 := snd_scan _ _
  have b (p : Grid×List Grid) : GraphScan.scan (project false) 0 ((prod grid (pack grid)) p)=pack grid p.2 := snd_scan _ _
  rw [roads,Compose.exact_result,lists,Compose.exact_result,dropTag,
    CompileMap.run_encoded _ _ _ Prod.snd a,CompileMap.run_encoded _ _ _ Prod.snd b]
  simpa only [List.map_map,Function.comp_def,CompileLists.flatten,concatC,List.flatMap_def] using
    (CompileLists.flatten grid).correct ((xs.map Prod.snd).map Prod.snd)

private def count := GraphScan.machine Fold.sizePass
private def repeated := Compose.machine (side false) count
private def visits := Compose.machine (get true (side true)) (Compose.machine roads count)
private def bridges := Compose.machine (get false (side true)) count

def number := CompileFirst.binary repeated (cat visits bridges) CompileUnary.productMachine

theorem number_ok (sh : Shape) (ls : List (ℚ×ℚ×ℚ)) : (execute number (forest sh ls) []).val=
    tally ((CycleHeader.fromList sh ls).val) := by
  let x:=forest sh ls
  have leftSide : (execute (side true) x []).val=pairWord (pack named sh.1) (pack grid sh.2) := halves true _ _
  have rightSide : (execute (side false) x []).val=pack scale ls := halves false _ _
  change (execute number x []).val=_
  rw [number,CompileFirst.run_binary,repeated,Compose.exact_result,rightSide,cat_ok,
    visits,Compose.exact_result,get_ok true _ _ _ _ leftSide,Compose.exact_result,
    bridges,Compose.exact_result,get_ok false _ _ _ _ leftSide]
  change (execute CompileUnary.productMachine (execute count (pack scale ls) []).val
    ((execute count (execute roads (pack named sh.1) []).val []).val++(execute count (pack grid sh.2) []).val)).val=_
  rw [roads_ok,count,Fold.count,Fold.count,Fold.count]
  change (execute CompileUnary.productMachine (tally ls.length)
    (tally (sh.1.flatMap (fun r=>r.2.2)).length++tally sh.2.length)).val=_
  rw [show ∀ n m,tally n++tally m=tally (n+m) from fun _ _=>(List.replicate_add ..).symm,CompileUnary.product_exact]
  change tally _=tally (ls.length*((CycleHeader.rows sh.1).val+sh.2.length))
  simp [CycleHeader.rows_exact,List.length_flatMap]

def tape (e : Early) := pairWord (pairWord (tally e.m) (pairWord (tally e.cap) (tally e.h)))
  (pairWord (forest e.shape e.scales) (pack point e.geo.2))

private def aux := Compose.machine (get true (side false)) number
def prep := mk (mk (get true (side true)) aux) (mk (get false (side true)) (get false (side false)))

theorem prep_ok (e : Early) : (execute prep (tape e) []).val=
    PrecisionHeader.entry e.m (cellCount e).val e.cap e.h e.geo.2 := by
  let x:=tape e
  have hl : (execute (side true) x []).val=pairWord (tally e.m) (pairWord (tally e.cap) (tally e.h)) := halves true _ _
  have hr : (execute (side false) x []).val=pairWord (forest e.shape e.scales) (pack point e.geo.2) := halves false _ _
  change (execute prep x []).val=_
  simp only [prep,mk_ok,get_ok _ _ _ _ _ hl,get_ok _ _ _ _ _ hr,aux,
    Compose.exact_result,Bool.false_eq_true,ite_false,ite_true,number_ok]
  rfl

def parameters (F : SingleSchedule.Constants) := Compose.machine prep (PrecisionHeader.parameters F)

theorem exact (F : SingleSchedule.Constants) (e : Early) : (execute (parameters F) (tape e) []).val=
    (prod signedInput signedInput) (RepeatedMachine.parameters F e).val := by
  rw [parameters,Compose.exact_result,prep_ok,PrecisionHeader.parameters_ok]

end MostLikelyDelaunay.PrecisionCells
