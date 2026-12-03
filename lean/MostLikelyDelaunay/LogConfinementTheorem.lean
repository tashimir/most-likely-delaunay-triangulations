-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.LogConfinementBands
import MostLikelyDelaunay.LogConfinementPolynomial

open MeasureTheory Polynomial

namespace MostLikelyDelaunay.LogConfinement

theorem confinement_criterion {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    (TailLaw (tail μ norm) ↔ ∃ a : ℝ, 0<a ∧ Integrable (fun z : E => (Real.log (1+‖z‖))^a) μ) ∧
    (TailLaw (tail μ norm) ↔ ∃ p : Polynomial ℝ, ∀ n : ℕ, 1≤n →
      1/2≤allInside μ norm n ((2:ℝ)^(p.eval (n:ℝ)))) :=
  ⟨⟨tail_to_moment μ continuous_norm.measurable norm_nonneg, moment_to_tail μ norm_nonneg⟩,
    probability_iff_polynomial μ continuous_norm.measurable⟩

theorem obstruction {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (h : ¬ TailLaw (tail μ norm)) (p : Polynomial ℝ) :
    ∃ n : ℕ, 1≤n ∧ allInside μ norm n ((2:ℝ)^(p.eval (n:ℝ))) < 1/2 := by
  by_contra! all
  exact h ((confinement_criterion μ).2.mpr ⟨p,all⟩)

end MostLikelyDelaunay.LogConfinement
