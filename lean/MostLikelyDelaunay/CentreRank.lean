-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankConclusion
import MostLikelyDelaunay.CountingMode

namespace MostLikelyDelaunay.CentreRank
open RankConclusion CountingMode RankNeighborhood RankPerturb
open RationalMode TieWitness TypeMaximum LineDensity Filter Set
open scoped Topology

theorem centre_rank : ∃ L : ℝ, ∀ᶠ n : ℕ in atTop, MeasuresRank (means n) L ∧
    ∀ U ∈ 𝓝 (means n), ∃ q : Fin (n+n)→ℚ, let b : Vector (n+n) := fun i=>(q i : ℝ)
      b∈U ∧ MeasuresRank b L ∧ ∃ t∈types n,∀ s∈types n,s≠t → prob b s<prob b t := by
  refine ⟨1+Real.log (192*constant),?_⟩
  filter_upwards [RankEndpoint.explicit_config constant_ge,eventually_ge_atTop 3] with n h hn
  obtain ⟨S,low⟩ := lower (n:=n) (by omega)
  obtain ⟨card,scores,upper⟩ := h S low
  have cp : 0<constant := zero_lt_one.trans_le constant_ge
  refine ⟨aggregate hn cp (centre n) card scores upper,?_⟩
  intro U nu
  obtain ⟨q,u,rd,sc,bd,uniqueMode⟩ := preserve (centre n) scores upper nu
  exact ⟨q,u,aggregate hn cp rd card sc bd,uniqueMode⟩

end MostLikelyDelaunay.CentreRank
