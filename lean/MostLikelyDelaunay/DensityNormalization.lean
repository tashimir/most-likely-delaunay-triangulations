-- Supports "Uniform convergence of test densities" in the paper.
import MostLikelyDelaunay.Truncation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory

namespace MostLikelyDelaunay.DensityNormalization

theorem integrate (μ : Measure ℝ) (g : ℝ → ℝ) (hm : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) = ∫ x, g x * f x := by
  rw [hlaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

theorem integral_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hm : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) : ∫ x, g x = 1 := by
  simpa using (integrate μ g hm h0 hlaw (fun _ => 1)).symm

theorem domination (μ : Measure ℝ) (g : ℝ → ℝ) {G : ℝ}
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) (hG : ∀ x, g x ≤ G) :
    μ ≤ ENNReal.ofReal G • volume := by
  rw [hlaw, ← withDensity_const]
  exact withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hG x))

theorem square_normalization (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    {G : ℝ} (hm : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hG : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    (∫ x, g x ∂μ) = (∫ x, g x ^ 2) ∧ 0 < (∫ x, g x ∂μ) ∧ (∫ x, g x ∂μ) ≤ G := by
  have h1 := integral_density μ g hm h0 hlaw
  have hi := integrable_of_integral_eq_one h1
  have hi₂ : Integrable (fun x => g x ^ 2) := by
    apply (hi.const_mul G).mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_mul_of_nonneg_right (hG x) (h0 x)
  have hiμ : Integrable g μ := by
    apply (integrable_const G).mono' hm.aestronglyMeasurable
    filter_upwards with x
    simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using hG x
  have eq : (∫ x, g x ∂μ) = ∫ x, g x^2 := by
    simpa [pow_two] using integrate μ g hm h0 hlaw g
  refine ⟨eq, ?_, ?_⟩
  · rw [eq,integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (g x)) hi₂]
    have same : Function.support (fun x => g x^2) = Function.support g := by
      ext x
      simp [Function.mem_support]
    rw [same, ← integral_pos_iff_support_of_nonneg h0 hi, h1]
    exact zero_lt_one
  · simpa using integral_mono hiμ (integrable_const G) hG

theorem bounded_representative (w : ℝ → ENNReal) (hw : AEMeasurable w volume)
    {G : ℝ} (hG : 0 ≤ G) (hcap : ∀ᵐ x ∂(volume : Measure ℝ), w x ≤ ENNReal.ofReal G) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ G) ∧
      (fun x => ENNReal.ofReal (g x)) =ᵐ[volume] w ∧
      volume.withDensity w = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let g := fun x => min ((hw.mk w x).toReal) G
  have heq : (fun x => ENNReal.ofReal (g x)) =ᵐ[volume] w := by
    filter_upwards [hw.ae_eq_mk,hcap] with x hx hle
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hG] at hreal
    dsimp [g]
    rw [←hx,min_eq_left hreal,ENNReal.ofReal_toReal hfin]
  exact ⟨g, hw.measurable_mk.ennreal_toReal.min measurable_const,
    fun _ => ⟨le_min ENNReal.toReal_nonneg hG,min_le_right ..⟩,
    heq,withDensity_congr_ae heq.symm⟩

end MostLikelyDelaunay.DensityNormalization
