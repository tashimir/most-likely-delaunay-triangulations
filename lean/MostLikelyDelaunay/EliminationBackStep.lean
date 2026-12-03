-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationRows
import MostLikelyDelaunay.CompileLists

namespace MostLikelyDelaunay.EliminationBackStep
open WordMachine CompilePair TMRegisterScan PlaneEmbeddingXor
open EliminationRows (wire vars)

def state (sol : Word) (history : List Word) := pairWord sol (bank history)
private def readPart (b : Bool) := GraphScan.machine (project b)

private def splitCall (left right op : Machine) :=
  KeepLeft.machine right (Compose.machine left op)

private theorem split_ok (left right op : Machine) (x : Word) :
    (execute (splitCall left right op) x []).val=
      (execute op (execute left x []).val (execute right x []).val).val := by
  rw [splitCall,KeepLeft.exact_result,Compose.exact_result]

private def top := Compose.machine (readPart false) (readPart true)
private def tail := Compose.machine (readPart false) (readPart false)

private theorem top_tail (sol pivot : Word) (hist : List Word) :
    (execute top (state sol (pivot::hist)) []).val=pivot ∧
    (execute tail (state sol (pivot::hist)) []).val=bank hist := by
  have form : state sol (pivot::hist)=pairWord sol (pairWord pivot (bank hist)) := rfl
  simp [form,top,tail,readPart,Compose.exact_result,project_ok]

private def bit := splitCall top (readPart true) EliminationRows.evalMachine
private def added := Compose.machine (splitCall bit (readPart true) join)
  (GraphScan.machine (CompileLists.unpackPass true))

def machine := splitCall added tail join

theorem step (n : ℕ) (p x : Row n) (history : List Word) :
    (execute machine (state (vars n x) (wire n p::history)) []).val=
      state (eval n p x::vars n x) history := by
  have head:=top_tail (vars n x) (wire n p) history
  have sol : (execute (readPart true) (state (vars n x) (wire n p::history)) []).val=vars n x :=
    project_ok true _ _
  rw [machine,split_ok,head.2,added,Compose.exact_result,split_ok,sol,join_ok,join_ok,
    CompileLists.append_exact,bit,split_ok,sol,head.1,EliminationRows.exact_eval]
  rfl

theorem state_length (sol : Word) (history : List Word) :
    (state sol history).length=2*sol.length+1+(bank history).length := by
  change (record sol++bank history).length=_
  rw [List.length_append,Bootstrap.record_size]

theorem step_shrinks (n : ℕ) (p x : Row n) (history : List Word) :
    (state (eval n p x::vars n x) history).length+(2*n+1)=
      (state (vars n x) (wire n p::history)).length := by
  simp only [state_length,List.length_cons,EliminationRows.vars_length]
  change _=2*n+1+(record (wire n p)++bank history).length
  rw [List.length_append,Bootstrap.record_size,EliminationRows.wire_length]
  omega

end MostLikelyDelaunay.EliminationBackStep
