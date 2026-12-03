-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.ProbabilityLaw

open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace MostLikelyDelaunay.Probability

theorem domination (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    (laws : ∀ u : ℂ, ‖u‖=1 → MeasurePreserving (fun z => inner ℝ u z) ν μ)
    {d : ℂ → ℝ} (hm : Measurable d) (pos : ∀ z,0≤d z) {M : ℝ} (cap : ∀ z,d z≤M)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → d z=d w)
    (density : ν=volume.withDensity (fun z => ENNReal.ofReal (d z))) :
    ∃ G : ℝ, 0≤G ∧ μ≤ENNReal.ofReal G • volume := by
  obtain ⟨G,hG,dom,_,proj⟩:=RadialProjection.of_planar_density hm pos cap radial ν density
  exact ⟨G,hG,by rw [←(laws 1 (by simp)).map_eq,(proj 1 (by simp)).map_eq]; exact dom⟩

end MostLikelyDelaunay.Probability
