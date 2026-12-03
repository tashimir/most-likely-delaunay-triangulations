-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CompileCutoff
import MostLikelyDelaunay.Rounding

namespace MostLikelyDelaunay.ScheduleMachine
open WordMachine FaceCost CompileStructural CompileUnary CompileCutoff
open GraphScan CompilePair SingleSchedule ParamArithmetic ParamSchedule
open scoped ParamArithmetic

private def index (a : Bool) (q : Fin 3) : Fin 10 :=
  ⟨(if a then 4 else 7)+q.val,by have:=q.isLt;cases a <;> simp <;> omega⟩

def selectPair : Pass 9 where
  move q b:=match q.val with
    | 0=>(1,none)
    | 1=>(if b then 2 else 3,none)
    | 2=>(index true 0,none)
    | 3=>(index false 0,none)
    | _=>
      let a:=decide (q.val<7)
      let j:Fin 3:=⟨(q.val-(if a then 4 else 7))%3,by omega⟩
      let z:=(project a).move j b
      (index a z.1,z.2)
  finish _:=none

private theorem from_index (a : Bool) (j : Fin 3) (w : Word) :
    scan selectPair (index a j) w=scan (project a) j w := by
  induction w generalizing j with
  | nil=>rfl
  | cons x w ih=>
    have eq: selectPair.move (index a j) x=(index a ((project a).move j x).1,((project a).move j x).2) := by
      cases a <;> fin_cases j <;> cases x <;> rfl
    simp only [scan,eq,ih]

private theorem choose_pair (b : Bool) (x y : Word) :
    (execute (GraphScan.machine selectPair) (pairWord [b] (pairWord x y)) []).val=(if b then x else y) := by
  rw [execute_scan]
  have p:=project_ok b x y
  rw [execute_scan] at p
  cases b <;> exact (from_index _ _ _).trans p

def branch [Width X] [Width Y] {a : Encoding X} {b : Encoding Y} {f : Code X Bool} {u v : Code X Y}
    (test : Native a flag f) (lo : Native a b u) (hi : Native a b v) : Native a b (Code.ifC f u v) where
  machine:=Compose.machine (pair test (pair lo hi)).machine (GraphScan.machine selectPair)
  correct x:=by
    rw [Compose.exact_result,(pair test (pair lo hi)).correct]
    change (execute _ (pairWord [f.val x] (pairWord (b (u.val x)) (b (v.val x)))) []).val=_
    rw [choose_pair]
    change _=b (if f.val x then u.val x else v.val x)
    cases f.val x <;> rfl

def rounded : Native tally tally roundPow where
  machine:=Rounding.widthMachine
  correct x:=by rw [roundPow_val];exact Rounding.exact_rounding x

def coarseN (F : Constants) : Native tally tally (coarse F) := power rounded F.K

def marginN (F : Constants) : Native tally fraction (margin F) :=
  let v:=times (fixed tally tally (coeff F).den) (power (coarseN F) 2)
  branch (leCode (fixed tally tally (2*(coeff F).num.natAbs)) v)
    (pair (fixed tally tally (coeff F).num.natAbs) v) (fixed tally fraction (1,2))

def denN (F : Constants) : Native fraction tally (RepeatedSchedule.denCode F) :=
  plusCode (right (compose (marginN F) (first tally tally))) (fixed fraction tally 1)

def cellsN : Native fraction tally RepeatedSchedule.cellsCode :=
  times (times (fixed fraction tally 13) (power (plusCode (second tally tally) (fixed fraction tally 1)) 3)) (first tally tally)

def planN (F : Constants) (k : ℕ) : Native fraction fraction (RepeatedSchedule.program F k) :=
  let base:=times (times (fixed fraction tally 64) (plusCode (denN F) (fixed fraction tally 1)))
    (plusCode cellsN (fixed fraction tally 1))
  let h:=power base k
  pair h (times (plusCode h (fixed fraction tally 4)) (denN F))

theorem exact_plan (F : Constants) (k m cap : ℕ) :
    (execute (planN F k).machine (fraction (m,cap)) []).val=
      fraction ((RepeatedSchedule.plan F k m cap).h,(RepeatedSchedule.plan F k m cap).reps) := by
  rw [(planN F k).correct,RepeatedSchedule.evaluated]

end MostLikelyDelaunay.ScheduleMachine
