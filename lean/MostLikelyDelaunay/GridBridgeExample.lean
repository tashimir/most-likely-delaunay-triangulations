-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridInstance

namespace MostLikelyDelaunay.GridBridgeExample

open PlaneLayoutGrid GridDrawingCheck GridInstance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def points : List (ℕ × ℕ) := [(0,0), (8,8), (14,1), (16,0), (13,2), (4,3), (10,5), (8,7), (8,6), (11,4)]
def edges : List (Fin 10 × Fin 10) := [(⟨0, by decide⟩,⟨2, by decide⟩), (⟨0, by decide⟩,⟨3, by decide⟩), (⟨1, by decide⟩,⟨2, by decide⟩), (⟨1, by decide⟩,⟨3, by decide⟩), (⟨2, by decide⟩,⟨3, by decide⟩), (⟨0, by decide⟩,⟨4, by decide⟩), (⟨1, by decide⟩,⟨4, by decide⟩), (⟨5, by decide⟩,⟨7, by decide⟩), (⟨5, by decide⟩,⟨8, by decide⟩), (⟨6, by decide⟩,⟨7, by decide⟩), (⟨6, by decide⟩,⟨8, by decide⟩), (⟨7, by decide⟩,⟨8, by decide⟩), (⟨5, by decide⟩,⟨9, by decide⟩), (⟨6, by decide⟩,⟨9, by decide⟩), (⟨4, by decide⟩,⟨9, by decide⟩)]

def result : GridInput points.length edges.length := data points edges (by decide) (by decide)

theorem graph_labels : result.g = edges.get := rfl

theorem plane : meetsOnlyAtEnds result := certifies _ (by decide +kernel)

theorem grid_size : ∀ v, result.x v≤2*10 ∧ result.y v≤2*10 := by decide +kernel

theorem cubic : RoutingInput.Cubic result.g := by
  change ∀ v : Fin 10, _ = 3
  decide +kernel

end MostLikelyDelaunay.GridBridgeExample
