-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CompileCutoff

namespace MostLikelyDelaunay.CompileSelect
open WordMachine GraphScan CompilePair
open CompileUnary (flag)

private def usePass (b : Bool) (q : Fin 3) : Fin 10 := ⟨(if b then 4 else 7)+q.val,by
  cases b <;> simp <;> omega⟩

private def runPass (b : Bool) (q : Fin 3) (x : Bool) : Fin 10 × Option Bool :=
  let z:=(project b).move q x
  (usePass b z.1,z.2)

def pass : Pass 9 where
  move q x := match q.val with
    | 0 => (1,none)
    | 1 => (if x then 2 else 3,none)
    | 2 => (usePass true 0,none)
    | 3 => (usePass false 0,none)
    | 4 => runPass true 0 x
    | 5 => runPass true 1 x
    | 6 => runPass true 2 x
    | 7 => runPass false 0 x
    | 8 => runPass false 1 x
    | _ => runPass false 2 x
  finish _ := none

private theorem follow (b : Bool) (q : Fin 3) (x : Word) :
    scan pass (usePass b q) x=scan (project b) q x := by
  induction x generalizing q with
  | nil => rfl
  | cons t x ih =>
    have h : pass.move (usePass b q) t=runPass b q t := by cases b <;> fin_cases q <;> rfl
    simp only [scan,h,runPass,ih]

def choose (test yes no : Machine) :=
  Compose.machine
    (KeepLeft.machine
      (KeepLeft.machine no (Compose.machine yes join))
      (Compose.machine test join))
    (GraphScan.machine pass)

theorem selected (test yes no : Machine) (x : Word) (b : Bool) (ht : (execute test x []).val=flag b) :
    (execute (choose test yes no) x []).val=if b then (execute yes x []).val else (execute no x []).val := by
  unfold choose
  rw [Compose.exact_result,KeepLeft.exact_result,KeepLeft.exact_result,
    Compose.exact_result,join_ok,Compose.exact_result,ht,join_ok,execute_scan]
  let u := (execute yes x []).val
  let v := (execute no x []).val
  have start : scan pass 0 (pairWord (flag b) (pairWord u v))=scan pass (usePass b 0) (pairWord u v) := by
    cases b <;> rfl
  rw [start,follow]
  exact (execute_scan (project b) _ []).symm.trans (project_ok b u v)

end MostLikelyDelaunay.CompileSelect
