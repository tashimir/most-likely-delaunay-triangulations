-- Supports "Uniform convergence of test densities" in the paper.
import Mathlib.MeasureTheory.Group.LIntegral
import MostLikelyDelaunay.LocalDensityResponse

open MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.MixtureDensity

theorem residual_density {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) {G : ℝ} (hcap : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (shift : Ω → ℝ) (hs : Measurable shift) :
    (ρ.prod μ).map (fun p => p.2 - shift p.1) =
      volume.withDensity (fun y => ENNReal.ofReal (∫ z, g (y + shift z) ∂ρ)) := by
  ext S hS
  have point (v : ℝ) : μ ((fun q : ℝ => q-v) ⁻¹' S) =
      ∫⁻ y in S, ENNReal.ofReal (g (y+v)) := by
    have hpre : MeasurableSet ((fun q : ℝ => q-v) ⁻¹' S) :=
      hS.preimage (measurable_id.sub_const v)
    rw [hlaw, withDensity_apply _ hpre, ← lintegral_indicator hpre, ← lintegral_indicator hS]
    let f := ((fun q : ℝ => q-v) ⁻¹' S).indicator (fun q => ENNReal.ofReal (g q))
    calc
      ∫⁻ q, f q = ∫⁻ y, f (y+v) := (lintegral_add_right_eq_self f v).symm
      _ = _ := by
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ S <;> simp [f, Set.indicator, hy]
  have hp : Measurable (fun p : Ω × ℝ => p.2 - shift p.1) :=
    measurable_snd.sub (hs.comp measurable_fst)
  rw [Measure.map_apply hp hS, Measure.prod_apply (hS.preimage hp), withDensity_apply _ hS]
  calc
    _ = ∫⁻ z, (∫⁻ y in S, ENNReal.ofReal (g (y+shift z))) ∂ρ := by
      apply lintegral_congr
      intro z
      exact point (shift z)
    _ = ∫⁻ y in S, ∫⁻ z, ENNReal.ofReal (g (y+shift z)) ∂ρ := by
      apply lintegral_lintegral_swap
      exact (ENNReal.measurable_ofReal.comp (hg.comp (measurable_snd.add
        (hs.comp measurable_fst)))).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      have hi : Integrable (fun z => g (y+shift z)) ρ :=
        (integrable_const G).mono' (hg.comp (measurable_const.add hs)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; apply hcap)
      exact (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun z => h0 (y+shift z))).symm

end MostLikelyDelaunay.MixtureDensity
