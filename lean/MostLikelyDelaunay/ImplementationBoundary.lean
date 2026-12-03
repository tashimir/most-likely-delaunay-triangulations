-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GraphWrapper
import MostLikelyDelaunay.Compose
import MostLikelyDelaunay.Collapse

namespace MostLikelyDelaunay.ImplementationBoundary
open MachineModel WordKernel WordMachine ClassesNative GraphWrapper
open RandomizedBridge ClassesEncoding

def WireImplementation (i : GraphCode) (p : Machine) : Prop :=
  ∀ w r,Legal w → rawBits i w≤r.length → (execute p w r).val.headD false=rawAnswer i w r

theorem compile_map (f : MapCode) (i : GraphCode) (p : Machine)
    (ok : ∀ x r,rawBits i (source f x)≤r.length →
      (execute p (source f x) r).val.headD false=rawAnswer i (source f x) r) :
    ∃ q : WordCode,SameTrials (FiniteReader.graphTrial f i) (wordKernel q) := by
  apply compiled_trial f i (Compose.machine f.val p)
  intro x r len
  rw [Compose.exact_result]
  exact ok x r len

theorem compilation_of_wrappers (wire : ∀ i,∃ p,WireImplementation i p) : Compilation basis := by
  intro f i
  obtain ⟨p,good⟩:=wire i
  exact compile_map f i p (fun x r len=>good _ r (f.property x) len)

theorem bounded_graph_word (f : MapCode) (i : GraphCode) (k : ℕ)
    (small : ∀ x,(source f x).length≤k) :
    ∃ q : WordCode,SameTrials (FiniteReader.graphTrial f i) (wordKernel q) := by
  apply compile_map f i (TrialTable.machine (dataTree i k))
  intro x r _
  rw [table_answer i k _ _ (small x)]
  rfl

end MostLikelyDelaunay.ImplementationBoundary
