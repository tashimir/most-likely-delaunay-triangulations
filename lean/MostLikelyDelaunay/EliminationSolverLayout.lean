-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationDescent
import MostLikelyDelaunay.EliminationBackStep

namespace MostLikelyDelaunay.EliminationSolverLayout
open WordMachine PlaneEmbeddingXor EliminationRows
open CompilePair (join join_ok pairWord project project_ok)
open CompileFirst (binary run_binary)
open EmptyMachine (fixed fixed_ok flip flip_run)
open EliminationPivot (matrix)
open EliminationDescent (wireState)
open EliminationBackStep (state)

private def side (b : Bool) := GraphScan.machine (project b)
private abbrev thenDo := Compose.machine
private def pushFirst := binary (side true) (fixed []) join
private def initialState := binary (side false) pushFirst join
private def downState (down : Machine) := binary initialState (side false) down
private def pickHist := thenDo (side false) (side false)
private def beforeUp (down : Machine) := binary (fixed []) (thenDo (downState down) pickHist) join
private def upState (down up : Machine) := binary (beforeUp down) (side false) up

private def affine : GraphScan.Pass 0 where
  move _ b :=(0,some b)
  finish _ := some false

private theorem include_constant (x : Word) : GraphScan.scan affine 0 x=x++[false] := by
  induction x with
  | nil=>rfl
  | cons a as ih=>exact congrArg (a::·) ih

private def result (down up : Machine) :=
  thenDo (thenDo (upState down up) (side true)) (GraphScan.machine affine)

private def feed (p q : Machine) :=
  KeepLeft.machine p (thenDo (fixed []) (flip q))

private theorem feed_ok (p q : Machine) (x r : Word) :
    (execute (feed p q) x r).val=(execute q (execute p x r).val []).val := by
  rw [feed,KeepLeft.exact_result,Compose.exact_result,fixed_ok,flip_run]

def machine (down up : Machine) := feed join (result down up)

theorem run (down up : Machine) (n : ℕ) (rs : List (Row n)) (rr : List (Row 0))
    (h : List Word) (sol : Word)
    (hd : (execute down (wireState n rs []) (List.replicate n true)).val=wireState 0 rr h)
    (hu : (execute up (state [] h) (List.replicate n true)).val=state sol []) :
    (execute (machine down up) (matrix n rs) (List.replicate n true)).val=sol++[false] := by
  let x:=pairWord (matrix n rs) (List.replicate n true)
  have left : (execute (side true) x []).val=matrix n rs := project_ok true _ _
  have right : (execute (side false) x []).val=List.replicate n true := project_ok false _ _
  have prim : (execute pushFirst x []).val=pairWord (matrix n rs) [] := by
    rw [pushFirst,run_binary,left,fixed_ok,join_ok]
  have ready : (execute initialState x []).val=wireState n rs [] := by
    rw [initialState,run_binary,right,prim,join_ok];rfl
  have desc : (execute (downState down) x []).val=wireState 0 rr h := by
    rw [downState,run_binary,ready,right,hd]
  have history : (execute (thenDo (downState down) pickHist) x []).val=TMRegisterScan.bank h := by
    rw [Compose.exact_result,desc,pickHist,Compose.exact_result,wireState]
    rw [show (execute (side false) (pairWord (List.replicate 0 true) (pairWord (matrix 0 rr) (TMRegisterScan.bank h))) []).val=
        pairWord (matrix 0 rr) (TMRegisterScan.bank h) from project_ok false _ _]
    exact project_ok false _ _
  have back : (execute (beforeUp down) x []).val=state [] h := by
    rw [beforeUp,run_binary,fixed_ok,history,join_ok];rfl
  have soln : (execute (upState down up) x []).val=state sol [] := by
    rw [upState,run_binary,back,right,hu]
  rw [machine,feed_ok,join_ok]
  change (execute (result down up) x []).val=_
  rw [result,Compose.exact_result,Compose.exact_result,soln]
  have project_sol : (execute (side true) (state sol []) []).val=sol := project_ok true _ _
  rw [project_sol,GraphScan.execute_scan,include_constant]

end MostLikelyDelaunay.EliminationSolverLayout
