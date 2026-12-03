-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RadialProjectionSharp
import MostLikelyDelaunay.ScalarWeights

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MostLikelyDelaunay.RadialProjection

theorem cell_weights {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ r, 0≤φ r)
    {M C₀ : ℝ} (hb : ∀ r, φ r≤M) (hc : 0<C₀)
    [IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r)))] :
    let ν := law (fun r => ENNReal.ofReal (φ r))
    let G := 2*√(M/Real.pi)
    ∃ (μ : Measure ℝ) (P : IsProbabilityMeasure μ),
      (∀ u : ℂ, ‖u‖=1 → MeasurePreserving (fun z => inner ℝ u z) ν μ) ∧
      ∃ J r t₁ : ℝ, 0<J ∧ J≤G ∧ 0<r ∧ r≤1/2 ∧ 0<t₁ ∧ t₁<1/4 ∧
        @UniformWeights.Bounds μ P C₀ J r G t₁ := by
  let ρ := fun r => ENNReal.ofReal (φ r)
  let μ := (law ρ).map Complex.re
  let prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff Complex.continuous_re.measurable.aemeasurable).2 inferInstance
  obtain ⟨_,_,_,sym,common⟩ := unit_projections hm hp hb
  refine ⟨μ,prob,common,?_⟩
  have mr : Measurable ρ := hm.ennreal_ofReal
  apply ScalarWeights.weight_bounds_of_ae_cap μ (density ρ) (density_measurable mr).aemeasurable
    (by positivity) _ (real_part_law mr) sym hc
  apply ae_of_all
  intro x
  have J := weighted_finite hm hp
  have fin : density ρ x≠∞ := ((slice_bound ρ mr (fun r => ENNReal.ofReal_le_ofReal (hb r)) x).trans_lt
    (by have := J.ne; finiteness)).ne
  have bound := ENNReal.ofReal_le_ofReal (sharp_density_bound hm hp hb x)
  change ENNReal.ofReal (density ρ x).toReal ≤ _ at bound
  rwa [ENNReal.ofReal_toReal fin] at bound

end MostLikelyDelaunay.RadialProjection
