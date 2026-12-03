-- Supports "Uniform convergence of test densities" in the paper.
import MostLikelyDelaunay.Truncation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory

namespace MostLikelyDelaunay.AffineDomination

theorem integral_le (μ : Measure ℝ) (G : ℝ) (hG : 0 ≤ G)
    (hdom : μ ≤ ENNReal.ofReal G • volume) (a : ℝ) (ha : 1/2 ≤ a) (b : ℝ)
    (h : ℝ → ℝ) (hn : ∀ y, 0 ≤ h y) (hi : Integrable h volume) :
    (∫ u, h (a*u+b) ∂μ) ≤ 2*G*(∫ y, h y) := by
  have hap : 0 < a := by linarith
  let f (y : ℝ) := h (y+b)
  have hf : Integrable f volume := (measurePreserving_add_right volume b).integrable_comp_of_integrable hi
  have hscaled : Integrable (fun u => f (a*u)) volume := hf.comp_mul_left' hap.ne'
  have bound := integral_mono_measure hdom (Filter.Eventually.of_forall fun u => hn (a*u+b))
    (hscaled.smul_measure ENNReal.ofReal_ne_top)
  change (∫ u, h (a*u+b) ∂μ) ≤ ∫ u, f (a*u) ∂(ENNReal.ofReal G • volume) at bound
  rw [integral_smul_measure, ENNReal.toReal_ofReal hG, Measure.integral_comp_mul_left,
    abs_of_nonneg (inv_nonneg.mpr hap.le), smul_eq_mul, smul_eq_mul] at bound
  have he : (∫ y, f y) = ∫ y, h y := integral_add_right_eq_self h b
  rw [he] at bound
  have hav : a⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hap).mpr (by linarith)
  have hpos : 0 ≤ ∫ y, h y := integral_nonneg hn
  calc
    _ ≤ _ := bound
    _ ≤ G*(2*∫ y, h y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hav hpos) hG
    _ = _ := by ring

end MostLikelyDelaunay.AffineDomination
