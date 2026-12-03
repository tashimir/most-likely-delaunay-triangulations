-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestSplitBounds
import MostLikelyDelaunay.FoldReverse

namespace MostLikelyDelaunay.ForestSplit
open WordMachine CompileStructural CompilePair ForestWalkCore
open ForestWalk (tape)
open ForestSplitStep (advance output)
open ForestSplitBounds (empty)
open CompileFirst (binary run_binary)
open GridForest

def init := binary (EmptyMachine.fixed [false,false]) FoldReverse.machine join
def machine := Compose.machine init
  (Fold.machine ForestSplitStep.machine ForestSplitBounds.width)

theorem exact_split [DecidableEq α] (enc : Encoding α) (inject : Function.Injective enc) (es : Edges α) :
    (execute machine (tape enc es) []).val=output enc (splitEdges es) := by
  have start : (execute init (tape enc es) []).val=
      Fold.state (output enc) (edge enc) (empty α) es.reverse := by
    rw [init,run_binary,EmptyMachine.fixed_ok,tape,FoldReverse.exact_reverse (edge enc),join_ok];rfl
  have run:=Fold.exact_fold (output enc) (edge enc) advance ForestSplitStep.machine
    ForestSplitBounds.width (ForestSplitStep.exact_step enc inject) (empty α)
    es.reverse (fun pre rest eq=>eq ▸ ForestSplitBounds.budget enc pre rest)
  rw [machine,Compose.exact_result,start,run,ForestSplitBounds.folds,List.reverse_reverse]

theorem finite_split {n : ℕ} (enc : Encoding (Fin n)) (inject : Function.Injective enc) (es : Edges (Fin n)) :
    (execute machine (tape enc es) []).val=output enc (PlaneEmbeddingKeys.split es).val := by
  rw [(PlaneEmbeddingKeys.split_spec es).1,exact_split enc inject]

private theorem unary_time (m : Machine) : ∃ c d : ℕ, ∀ w : Word,
    (execute m w []).cost≤c*(w.length+1)^d := by
  obtain ⟨c,d,bound⟩:=WordMachine.cost m
  exact ⟨c,d,fun w=>by have h:=bound w []; simp only [List.length_nil,Nat.add_zero] at h; omega⟩

theorem time : ∃ c d : ℕ, ∀ w : Word, (execute machine w []).cost≤c*(w.length+1)^d :=
  unary_time machine

end MostLikelyDelaunay.ForestSplit
