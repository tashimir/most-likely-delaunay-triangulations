-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.LogConfinementMoment

open MeasureTheory Set

namespace MostLikelyDelaunay.LawsMoment

variable {Ω : Type*} [MeasurableSpace Ω]

theorem one_add_rpow_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    (1 + x) ^ a ≤ 2 ^ a * (1 + x ^ a) := by
  have h2 : 0 ≤ (2:ℝ) ^ a := Real.rpow_nonneg (by norm_num) a
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx a
  rcases le_total x 1 with h | h
  · have h1 : (1 + x) ^ a ≤ 2 ^ a := Real.rpow_le_rpow (by linarith) (by linarith) ha
    nlinarith
  · have h1 : (1 + x) ^ a ≤ (2 * x) ^ a := Real.rpow_le_rpow (by linarith) (by linarith) ha
    rw [Real.mul_rpow (by norm_num) hx] at h1
    nlinarith

theorem log_rpow_le {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    Real.log (1 + x) ^ b ≤ (b / a) ^ b * 2 ^ a * (1 + x ^ a) := by
  have e : 0 < a / b := div_pos ha hb
  have l0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have l1 : Real.log (1 + x) ≤ (1 + x) ^ (a / b) / (a / b) := Real.log_le_rpow_div (by linarith) e
  have l2 : Real.log (1 + x) ^ b ≤ ((1 + x) ^ (a / b) / (a / b)) ^ b :=
    Real.rpow_le_rpow l0 l1 hb.le
  have l3 : ((1 + x) ^ (a / b) / (a / b)) ^ b = (b / a) ^ b * (1 + x) ^ a := by
    have p : 0 ≤ (1 + x) ^ (a / b) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv, Real.mul_rpow p (by positivity), ← Real.rpow_mul (by linarith), inv_div,
      show a / b * b = a by field_simp, mul_comm]
  rw [l3] at l2
  calc Real.log (1 + x) ^ b ≤ (b / a) ^ b * (1 + x) ^ a := l2
    _ ≤ (b / a) ^ b * (2 ^ a * (1 + x ^ a)) :=
        mul_le_mul_of_nonneg_left (one_add_rpow_le hx ha.le) (by positivity)
    _ = (b / a) ^ b * 2 ^ a * (1 + x ^ a) := by ring

theorem log_moment {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : ∀ x, 0 ≤ X x)
    (hm : AEMeasurable X μ) {a : ℝ} (ha : 0 < a) (hi : Integrable (fun x => X x ^ a) μ)
    {b : ℝ} (hb : 0 < b) : Integrable (fun x => Real.log (1 + X x) ^ b) μ := by
  have meas : AEStronglyMeasurable (fun x => Real.log (1 + X x) ^ b) μ :=
    ((Real.measurable_log.comp_aemeasurable (aemeasurable_const.add hm)).pow_const b).aestronglyMeasurable
  have major : Integrable (fun x => (b / a) ^ b * 2 ^ a * (1 + X x ^ a)) μ :=
    ((integrable_const 1).add hi).const_mul _
  refine major.mono' meas (ae_of_all _ fun x => ?_)
  have l0 : 0 ≤ Real.log (1 + X x) := Real.log_nonneg (by linarith [hX x])
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg l0 b)]
  exact log_rpow_le (hX x) ha hb

theorem hasMoment {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : ∀ x, 0 ≤ X x)
    (hm : AEMeasurable X μ) {a : ℝ} (ha : 0 < a) (hi : Integrable (fun x => X x ^ a) μ) :
    LogConfinement.HasMoment μ X :=
  ⟨1, one_pos, log_moment hX hm ha hi one_pos⟩

theorem tail_of_moment {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : ∀ x, 0 ≤ X x)
    (hm : AEMeasurable X μ) {a : ℝ} (ha : 0 < a) (hi : Integrable (fun x => X x ^ a) μ) :
    LogConfinement.TailLaw (LogConfinement.tail μ X) :=
  LogConfinement.moment_to_tail μ hX (hasMoment hX hm ha hi)

theorem tail_of_norm_moment (ν : Measure ℂ) [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a)
    (hi : Integrable (fun z : ℂ => ‖z‖ ^ a) ν) :
    LogConfinement.TailLaw (LogConfinement.tail ν norm) :=
  tail_of_moment (fun z => norm_nonneg z) continuous_norm.measurable.aemeasurable ha hi

theorem tail_of_bounded (ν : Measure ℂ) [IsProbabilityMeasure ν] {R : ℝ}
    (h : ν {z : ℂ | R < ‖z‖} = 0) : LogConfinement.TailLaw (LogConfinement.tail ν norm) := by
  apply tail_of_norm_moment ν one_pos
  have hb : ∀ᵐ z ∂ν, ‖z‖ ≤ R := by
    rw [ae_iff]
    simpa only [not_le] using h
  refine (integrable_const R).mono'
    ((continuous_norm.measurable.pow_const (1:ℝ)).aestronglyMeasurable) (hb.mono fun z hz => ?_)
  rw [Real.rpow_one, norm_norm]
  exact hz

end MostLikelyDelaunay.LawsMoment
