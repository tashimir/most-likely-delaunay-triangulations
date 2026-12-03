-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RadialProjectionSlice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.RadialProjection

theorem weighted_slice (ρ : ℝ → ℝ≥0∞) (x : ℝ) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal y * ρ (radius x y)) ≤ weighted ρ := by
  let f := radius x
  have pos (y : ℝ) (hy : 0<y) : 0<f y := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hy))
  have dh (y : ℝ) (hy : y∈Ioi (0:ℝ)) : HasDerivWithinAt f (y/f y) (Ioi 0) y := by
    have d : HasDerivAt (fun z : ℝ => z^2) (2*y) y := by simpa using hasDerivAt_pow 2 y
    have u : HasDerivAt (fun z : ℝ => x^2+z^2) (0+2*y) y := (hasDerivAt_const y (x^2)).add d
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt (fun z : ℝ => √(x^2+z^2)) (y/√(x^2+y^2)) y
    convert u.sqrt (Real.sqrt_pos.1 (pos y hy)).ne' using 1
    ring
  have mon : MonotoneOn f (Ioi (0:ℝ)) := by
    intro a ha b _ h; apply Real.sqrt_le_sqrt
    exact add_le_add_right (pow_le_pow_left₀ (le_of_lt ha) h 2) _
  have subst := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi dh mon
    (fun r => ENNReal.ofReal r * ρ r)
  refine le_trans ?_ (le_trans subst.symm.le (lintegral_mono_set (fun r ⟨y,hy,eq⟩ => eq ▸ pos y hy)))
  apply lintegral_mono_ae
  apply (ae_restrict_mem measurableSet_Ioi).mono
  intro y hy
  rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg (le_of_lt hy) (pos y hy).le),div_mul_cancel₀ _ (pos y hy).ne']

theorem tent_bound {f : ℝ → ℝ} {M a : ℝ} (ha : 0<a) (h0 : ∀ y,0≤f y) (hM : ∀ y,f y≤M)
    (hi : IntegrableOn f (Ioi 0)) (hw : IntegrableOn (fun y => y*f y) (Ioi 0)) :
    a * (∫ y in Ioi (0:ℝ), f y) ≤ M*a^2/2 + ∫ y in Ioi (0:ℝ), y*f y := by
  let tent := (Ioc 0 a).indicator (fun y : ℝ => M*(a-y))
  have ic : IntervalIntegrable (fun y : ℝ => M*(a-y)) volume 0 a :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable ..
  have it : Integrable tent := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 ic)
  have area : (∫ y in Ioi (0:ℝ), tent y)=M*a^2/2 := by
    dsimp [tent]; rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (fun y hy => hy.1),← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_const_mul]
    have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 a := continuous_id.intervalIntegrable ..
    rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => a) (g:=fun x : ℝ => x) (intervalIntegrable_const) h1,
      intervalIntegral.integral_const,integral_id]
    simp only [sub_zero,smul_eq_mul,zero_pow (by decide : 2≠0)]; ring
  have comp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), a*f y ≤ tent y + y*f y := by
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro y hy
    by_cases hh : y≤a
    · simp only [tent,indicator_of_mem (show y∈Ioc 0 a from ⟨hy,hh⟩)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hM y))]
    · simp only [tent,indicator_of_notMem (show y∉Ioc 0 a from fun h => hh h.2),zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hh) (h0 y)
  have bound := integral_mono_ae (hi.const_mul a) (it.integrableOn.add hw) comp
  simp only [Pi.add_apply] at bound
  rwa [integral_const_mul,integral_add it.integrableOn hw,area] at bound

end MostLikelyDelaunay.RadialProjection
