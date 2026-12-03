-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.LawsRadial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.LawsGaussianTail
open RadialProjection

noncomputable section

private theorem hasDerivAt_primitive (r : ℝ) :
    HasDerivAt (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
  have h0 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-(2 * r) / 2) r := h0.neg.div_const 2
  have h3 : HasDerivAt (fun r : ℝ => -Real.exp (-r ^ 2 / 2))
      (-(Real.exp (-r ^ 2 / 2) * (-(2 * r) / 2))) r := h1.exp.neg
  convert h3 using 1
  ring

private theorem tendsto_primitive :
    Tendsto (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => -r ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const (by norm_num)
  have h2 := (Real.tendsto_exp_atBot.comp h1).neg
  simpa using h2

private theorem continuous_primitive : Continuous (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) :=
  (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).neg

private theorem integrand_nonneg {R : ℝ} (hR : 0 ≤ R) :
    ∀ r ∈ Ioi R, 0 ≤ r * Real.exp (-r ^ 2 / 2) :=
  fun _ hr => mul_nonneg (hR.trans (le_of_lt hr)) (Real.exp_pos _).le

theorem integral_tail {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Ioi R, r * Real.exp (-r ^ 2 / 2) = Real.exp (-R ^ 2 / 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (g' := fun r : ℝ => r * Real.exp (-r ^ 2 / 2))
    continuous_primitive.continuousWithinAt (fun r _ => hasDerivAt_primitive r)
    (integrand_nonneg hR) tendsto_primitive
  rw [h]
  ring

theorem two_pi_alpha_sq : 2 * Real.pi * NormalCDF.alpha ^ 2 = 1 := by
  rw [NormalCDF.alpha, inv_pow, Real.sq_sqrt (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

theorem gaussian_outside {R : ℝ} (hR : 0 ≤ R) :
    PlanarGaussian.law {z : ℂ | R < ‖z‖} = ENNReal.ofReal (Real.exp (-R ^ 2 / 2)) := by
  let φ : ℝ → ℝ := fun r => NormalCDF.alpha ^ 2 * Real.exp (-r ^ 2 / 2)
  have mφ : Measurable fun r => ENNReal.ofReal (φ r) := Measurable.ennreal_ofReal (by fun_prop)
  have e : PlanarGaussian.law = law (fun r => ENNReal.ofReal (φ r)) := by
    rw [PlanarGaussian.law_eq_withDensity]
    rfl
  have int : IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2 / 2)) (Ioi R) :=
    integrableOn_Ioi_deriv_of_nonneg continuous_primitive.continuousWithinAt
      (fun r _ => hasDerivAt_primitive r) (integrand_nonneg hR) tendsto_primitive
  have eq : ∀ r ∈ Ioi R, ENNReal.ofReal r * ENNReal.ofReal (φ r) =
      ENNReal.ofReal (NormalCDF.alpha ^ 2 * (r * Real.exp (-r ^ 2 / 2))) := by
    intro r hr
    rw [← ENNReal.ofReal_mul (hR.trans (le_of_lt hr))]
    congr 1
    ring
  have nn : 0 ≤ᵐ[volume.restrict (Ioi R)]
      fun r : ℝ => NormalCDF.alpha ^ 2 * (r * Real.exp (-r ^ 2 / 2)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (sq_nonneg _) (integrand_nonneg hR r hr)
  rw [e, LawsRadial.law_outside mφ hR, setLIntegral_congr_fun measurableSet_Ioi eq,
    ← ofReal_integral_eq_lintegral_ofReal (int.const_mul _) nn, integral_const_mul,
    integral_tail hR, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, two_pi_alpha_sq, one_mul]

theorem gaussian_tail {R : ℝ} (hR : 0 ≤ R) :
    PlanarGaussian.law.real {z : ℂ | R < ‖z‖} = Real.exp (-R ^ 2 / 2) := by
  rw [measureReal_def, gaussian_outside hR, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end

end MostLikelyDelaunay.LawsGaussianTail
