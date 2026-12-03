-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.RadialProjectionPolar
import MostLikelyDelaunay.LogConfinementMoment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.HeavyTailsRadial

theorem lintegral_norm (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z : ℂ, F ‖z‖ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal s * F s := by
  let S : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let f := fun r : ℝ => ENNReal.ofReal r * F r
  have mf : Measurable f := measurable_id.ennreal_ofReal.mul hF
  have pol := Complex.lintegral_comp_polarCoord_symm (fun z => F ‖z‖)
  have same : ∀ p ∈ S, ENNReal.ofReal p.1 • F ‖Complex.polarCoord.symm p‖ = f p.1 := by
    intro p hp; rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]; rfl
  change (∫⁻ p in S, _) = _ at pol
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) same] at pol
  rw [← pol]
  change (∫⁻ p in (Ioi (0:ℝ)) ×ˢ Ioo (-Real.pi) Real.pi, f p.1 ∂(volume : Measure (ℝ × ℝ))) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun p : ℝ × ℝ => f p.1) ((mf.comp measurable_fst).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
    lintegral_mul_const _ mf]
  exact mul_comm _ _

theorem law_univ (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    RadialProjection.law ρ univ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal s * ρ s := by
  rw [RadialProjection.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_norm ρ hρ

theorem law_outside (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) {R : ℝ} (hR : 0 ≤ R) :
    RadialProjection.law ρ {z : ℂ | R < ‖z‖} =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi R, ENNReal.ofReal s * ρ s := by
  have hs : MeasurableSet {z : ℂ | R < ‖z‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  rw [RadialProjection.law, withDensity_apply _ hs, ← lintegral_indicator hs]
  have e1 : ({z : ℂ | R < ‖z‖}.indicator fun z => ρ ‖z‖) = fun z => (Ioi R).indicator ρ ‖z‖ := by
    funext z
    by_cases h : R < ‖z‖
    · rw [indicator_of_mem (show z ∈ {z : ℂ | R < ‖z‖} from h),
        indicator_of_mem (show ‖z‖ ∈ Ioi R from h)]
    · rw [indicator_of_notMem (show z ∉ {z : ℂ | R < ‖z‖} from h),
        indicator_of_notMem (show ‖z‖ ∉ Ioi R from h)]
  rw [e1, lintegral_norm _ (hρ.indicator measurableSet_Ioi), ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  congr 2
  funext s
  by_cases h : R < s
  · have h0 : s ∈ Ioi (0:ℝ) := lt_of_le_of_lt hR h
    rw [indicator_of_mem h0, indicator_of_mem (show s ∈ Ioi R from h),
      indicator_of_mem (show s ∈ Ioi R from h)]
  · rw [indicator_of_notMem (show s ∉ Ioi R from h)]
    by_cases h0 : s ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem h0, indicator_of_notMem (show s ∉ Ioi R from h), mul_zero]
    · rw [indicator_of_notMem h0]

theorem lintegral_Ioi_deriv {F F' : ℝ → ℝ} {a l : ℝ} (hcont : ContinuousWithinAt F (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt F (F' x) x) (hpos : ∀ x ∈ Ioi a, 0 ≤ F' x)
    (hlim : Tendsto F atTop (𝓝 l)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (F' x) = ENNReal.ofReal (l - F a) := by
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hpos x hx)]

theorem setLIntegral_Ioc_eq_zero {g : ℝ → ℝ≥0∞} {a b : ℝ} (h : ∀ x ∈ Ioo a b, g x = 0) :
    ∫⁻ x in Ioc a b, g x = 0 := by
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr_fun measurableSet_Ioo h, lintegral_zero]

theorem setLIntegral_Ioi_split (g : ℝ → ℝ≥0∞) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Ioi a, g x = (∫⁻ x in Ioc a b, g x) + ∫⁻ x in Ioi b, g x := by
  have h := lintegral_union (μ := volume) (f := g) measurableSet_Ioi (Ioc_disjoint_Ioi_same (a := a) (b := b))
  rwa [Ioc_union_Ioi_eq_Ioi hab] at h

theorem rpow_mul_exp_neg_le {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    y ^ k * Real.exp (-y) ≤ (Nat.factorial ⌈k⌉₊ : ℝ) := by
  have hpos : (0:ℝ) < Nat.factorial ⌈k⌉₊ := by exact_mod_cast Nat.factorial_pos _
  rcases le_or_gt y 1 with h1 | h1
  · have a1 : y ^ k ≤ 1 := Real.rpow_le_one hy h1 hk
    have a2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have a3 : (1:ℝ) ≤ Nat.factorial ⌈k⌉₊ := by exact_mod_cast Nat.factorial_pos _
    nlinarith [Real.exp_pos (-y), Real.rpow_nonneg hy k]
  · have hm : y ^ k ≤ y ^ ⌈k⌉₊ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil k)
    have he := Real.pow_div_factorial_le_exp y hy ⌈k⌉₊
    rw [div_le_iff₀ hpos] at he
    have hx := Real.exp_pos y
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hx]
    nlinarith

theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-(1/2))
  have hx : Real.exp (1/2) * Real.exp (-(1/2)) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (1/2)
  have h2 : Real.exp (1/2) ≤ 2 := by nlinarith
  have : Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem half_le_log_two : 1/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

end MostLikelyDelaunay.HeavyTailsRadial
