-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.CauchyProjection
import MostLikelyDelaunay.HeavyTailsLog

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.CauchyLogTails
open Truncation EllipticLaw CauchyProjection

theorem sqrt_mul_log_rpow_tendsto (η : ℝ) :
    Tendsto (fun t : ℝ => √t * Real.log t⁻¹ ^ η) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop η (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_inv_nhdsGT_zero
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp]
  rw [Real.inv_rpow ht'.le, div_inv_eq_mul, Real.sqrt_eq_rpow, mul_comm]

section LogTails
open HeavyTailsLog

theorem log_joint_ge {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (ht1 : t ≤ 1/16) :
    1 / 2 * Real.log (2 / t) ^ (-η) ≤ joint (projection (law η)) t t := by
  have := isProbability hη
  have : IsProbabilityMeasure (RadialProjection.law fun r => ENNReal.ofReal (profile η r)) :=
    (inferInstance : IsProbabilityMeasure (law η))
  have h : (law η).real {z : ℂ | 2 / t < ‖z‖} ≤ 2 * joint (projection (law η)) t t :=
    joint_ge_tail (fun r => ENNReal.ofReal (profile η r)) (profile_measurable η).ennreal_ofReal ht
  have he : Real.exp 1 ≤ 2 / t := by
    rw [le_div_iff₀ ht]; nlinarith [HeavyTailsRadial.exp_one_le_four, Real.exp_pos 1]
  have hT : (law η).real {z : ℂ | 2 / t < ‖z‖} = Real.log (2 / t) ^ (-η) := T_of_ge hη he
  linarith

theorem log_mean_le {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (ht1 : t ≤ 1/16) :
    mean (projection (law η)) t ≤ √t + (Real.log t⁻¹ / 2) ^ (-η) := by
  have := isProbability hη
  have hR := mean_le_tail (law η) ht.le (Real.sqrt_nonneg t⁻¹)
  have h16 : 16 ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht]; linarith
  have he : Real.exp 1 ≤ √t⁻¹ := by
    have h4 : (4:ℝ) ≤ √t⁻¹ := by
      rw [show (4:ℝ) = √(4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [HeavyTailsRadial.exp_one_le_four]
  have hT : (law η).real {z : ℂ | √t⁻¹ < ‖z‖} = (Real.log t⁻¹ / 2) ^ (-η) := by
    rw [← Real.log_sqrt (inv_nonneg.2 ht.le)]; exact T_of_ge hη he
  have hs : t * √t⁻¹ = √t := by
    rw [Real.sqrt_inv]
    have := Real.mul_self_sqrt ht.le
    have hp : 0 < √t := Real.sqrt_pos.2 ht
    field_simp
    linarith
  rw [hT, hs] at hR
  exact hR

theorem log_comparable {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (4:ℝ) ^ (-η) / 4 * mean (projection (law η)) t ≤
      joint (projection (law η)) t t := by
  have hsmall := (tendsto_order.1 (sqrt_mul_log_rpow_tendsto η)).2 1 one_pos
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16), hsmall] with t ht hst
  have ht0 := ht.1
  set L := Real.log t⁻¹ with hLdef
  have h16 : 16 ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; linarith [ht.2]
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by linarith
  set X := (L / 2) ^ (-η) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  have hlog2t : Real.log (2 / t) = Real.log 2 + L := by
    rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero ht0.ne')]
  have hj : 1 / 2 * ((4:ℝ) ^ (-η) * X) ≤ joint (projection (law η)) t t := by
    refine le_trans ?_ (log_joint_ge hη ht0 ht.2)
    have hle : Real.log (2 / t) ≤ 4 * (L / 2) := by rw [hlog2t]; linarith
    have hpos : 0 < Real.log (2 / t) := by rw [hlog2t]; linarith
    have := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -η ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at this
    linarith
  have hm := log_mean_le hη ht0 ht.2
  have hsq : √t ≤ X := by
    have hp : 0 < (L / 2) ^ η := Real.rpow_pos_of_pos (by linarith) _
    have hmono : (L / 2) ^ η ≤ L ^ η := Real.rpow_le_rpow (by linarith) (by linarith) hη.le
    rw [hX, Real.rpow_neg (by linarith), ← one_div, le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg t)
    linarith
  have h4 : 0 < (4:ℝ) ^ (-η) := Real.rpow_pos_of_pos (by norm_num) _
  have : mean (projection (law η)) t ≤ 2 * X := by linarith
  nlinarith

theorem log_ratio_not_tendsto {η : ℝ} (hη : 0 < η) :
    ¬ Tendsto (fun t => joint (projection (law η)) t t / mean (projection (law η)) t)
      (𝓝[>] 0) (𝓝 0) := by
  intro h
  have := isProbability hη
  have c0 : (0:ℝ) < (4:ℝ) ^ (-η) / 4 := by positivity
  have hlt := (tendsto_order.1 h).2 _ c0
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < mean (projection (law η)) t := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)] with t ht
    have hj := log_joint_ge hη ht.1 ht.2
    have hl : 0 < Real.log (2 / t) := Real.log_pos (by rw [lt_div_iff₀ ht.1]; linarith [ht.2])
    have : 0 < 1 / 2 * Real.log (2 / t) ^ (-η) := by positivity
    linarith [joint_le_mean_right (projection (law η)) ht.1.le ht.1.le]
  obtain ⟨t, h1, h2, h3⟩ := ((log_comparable hη).and (hlt.and hpos)).exists
  rw [div_lt_iff₀ h3] at h2
  linarith

end LogTails

end MostLikelyDelaunay.CauchyLogTails
