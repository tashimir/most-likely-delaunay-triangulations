-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridPeelSearchCost
import MostLikelyDelaunay.GridRecoveredInputShell
import MostLikelyDelaunay.PlaneEmbeddingHandshake

namespace MostLikelyDelaunay.GridRecoveredInputDisk
open GridForest PlaneEmbeddingPorts PlaneEmbeddingForest PlaneEmbeddingInput BitGridInputEmbedding GridEdgeListProducer GridPeelSearchCost

theorem component_candidate_calls {n : ℕ} (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ rs,GridEdgeListProducer.rotation es v=some rs ∧ ∃ s : Arc,(arcRows rs).head?=some s ∧
      let c := collar n rs s
      calls s.1 s.2 c.2.1 c.1.length c.1 [s.1,c.2.2,s.2]≤49*(localVertices es v).card^2 := by
  obtain ⟨rs,hr,s,hs,K,D,_⟩ := input_disk_original es v degree simple planar
  refine ⟨rs,hr,s,hs,?_⟩
  have size := active_bound es v degree simple planar rs hr s
  have hits := disk_calls D (collar n rs s).1.length
  exact hits.trans ((Nat.mul_le_mul size size).trans_eq (by ring))
end MostLikelyDelaunay.GridRecoveredInputDisk
