-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.LawsRadial

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.CauchyProjection
open Truncation EllipticLaw

theorem inner_one (z : ℂ) : inner ℝ (1:ℂ) z = z.re := by
  change (z * star (1:ℂ)).re = z.re; simp

theorem inner_I (z : ℂ) : inner ℝ Complex.I z = z.im := by
  change (z * star Complex.I).re = z.im; simp

instance proj_prob (ν : Measure ℂ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (projection ν) := by
  unfold projection
  infer_instance

theorem integral_projection (ν : Measure ℂ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂projection ν = ∫ z, F z.re ∂ν := by
  unfold projection
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
  simp only [inner_one]

theorem integral_re_eq_im (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ z, F z.re ∂RadialProjection.law ρ = ∫ z, F z.im ∂RadialProjection.law ρ := by
  have h := RadialProjection.common ρ hρ (u := 1) (v := Complex.I) (by simp)
  have e1 : ∫ z, F z.im ∂RadialProjection.law ρ =
      ∫ x, F x ∂(RadialProjection.law ρ).map (fun z => inner ℝ Complex.I z) := by
    rw [integral_map (by fun_prop) hF.aestronglyMeasurable]; simp only [inner_I]
  have e2 : ∫ z, F z.re ∂RadialProjection.law ρ =
      ∫ x, F x ∂(RadialProjection.law ρ).map (fun z => inner ℝ (1:ℂ) z) := by
    rw [integral_map (by fun_prop) hF.aestronglyMeasurable]; simp only [inner_one]
  rw [e1, e2, h]

theorem clip_mono {a b x y : ℝ} (h : a * |x| ≤ b * |y|) : clip a x ≤ clip b y :=
  min_le_min_right 1 h

theorem integrable_comp (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ → ℝ} (hf : Measurable f)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun z => clip t (f z)) ν :=
  (integrable_const (1:ℝ)).mono' ((measurable_clip t).comp hf).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg ht _)]; exact clip_le_one _ _)

theorem integrable_comp_sq (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ → ℝ} (hf : Measurable f)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun z => clip t (f z) * clip t (f z)) ν :=
  (integrable_const (1:ℝ)).mono' (((measurable_clip t).comp hf).mul
      ((measurable_clip t).comp hf)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      have h0 := clip_nonneg ht (f z)
      have h1 := clip_le_one t (f z)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 h0)]; nlinarith)

theorem mean_le (ν : Measure ℂ) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    mean (projection ν) t ≤ ∫ z, clip t ‖z‖ ∂ν := by
  unfold mean
  rw [integral_projection ν (measurable_clip t)]
  refine integral_mono (integrable_comp ν Complex.measurable_re ht)
    (integrable_comp ν measurable_norm ht) fun z => clip_mono ?_
  rw [abs_norm]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) ht

theorem joint_le (ν : Measure ℂ) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    joint (projection ν) t t ≤ ∫ z, clip t ‖z‖ * clip t ‖z‖ ∂ν := by
  unfold joint
  rw [integral_projection ν (F := fun x => clip t x * clip t x) ((measurable_clip t).mul (measurable_clip t))]
  refine integral_mono (integrable_comp_sq ν Complex.measurable_re ht)
    (integrable_comp_sq ν measurable_norm ht) fun z => ?_
  have h : clip t z.re ≤ clip t ‖z‖ := clip_mono (by
    rw [abs_norm]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) ht)
  exact mul_self_le_mul_self (clip_nonneg ht _) h

theorem clip_half_le {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    clip (t/2) ‖z‖ ≤ clip t z.re ∨ clip (t/2) ‖z‖ ≤ clip t z.im := by
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.im| |z.re| with h | h
  · left; apply clip_mono; rw [abs_norm]; nlinarith
  · right; apply clip_mono; rw [abs_norm]; nlinarith

theorem mean_ge (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) [IsProbabilityMeasure (RadialProjection.law ρ)]
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, clip (t/2) ‖z‖ ∂RadialProjection.law ρ ≤ 2 * mean (projection (RadialProjection.law ρ)) t := by
  set ν := RadialProjection.law ρ
  have e := integral_re_eq_im ρ hρ (measurable_clip t)
  have hre := integrable_comp ν Complex.measurable_re ht
  have him := integrable_comp ν Complex.measurable_im ht
  have : 2 * mean (projection ν) t = ∫ z, (clip t z.re + clip t z.im) ∂ν := by
    rw [integral_add hre him, mean, integral_projection ν (measurable_clip t), ← e]; ring
  rw [this]
  refine integral_mono (integrable_comp ν measurable_norm (by linarith)) (hre.add him) fun z => ?_
  rcases clip_half_le ht z with h | h
  · linarith [clip_nonneg ht z.im]
  · linarith [clip_nonneg ht z.re]

theorem joint_ge (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) [IsProbabilityMeasure (RadialProjection.law ρ)]
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, clip (t/2) ‖z‖ * clip (t/2) ‖z‖ ∂RadialProjection.law ρ ≤
      2 * joint (projection (RadialProjection.law ρ)) t t := by
  set ν := RadialProjection.law ρ
  have e := integral_re_eq_im ρ hρ (F := fun x => clip t x * clip t x) ((measurable_clip t).mul (measurable_clip t))
  have hre := integrable_comp_sq ν Complex.measurable_re ht
  have him := integrable_comp_sq ν Complex.measurable_im ht
  have : 2 * joint (projection ν) t t =
      ∫ z, (clip t z.re * clip t z.re + clip t z.im * clip t z.im) ∂ν := by
    rw [integral_add hre him, joint,
      integral_projection ν (F := fun x => clip t x * clip t x) ((measurable_clip t).mul (measurable_clip t)),
      ← e]; ring
  rw [this]
  refine integral_mono (integrable_comp_sq ν measurable_norm (by linarith)) (hre.add him) fun z => ?_
  have h0 := clip_nonneg (by linarith : 0 ≤ t/2) ‖z‖
  rcases clip_half_le ht z with h | h
  · nlinarith [mul_self_le_mul_self h0 h, mul_self_nonneg (clip t z.im)]
  · nlinarith [mul_self_le_mul_self h0 h, mul_self_nonneg (clip t z.re)]

theorem mean_le_tail (ν : Measure ℂ) [IsProbabilityMeasure ν] {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    mean (projection ν) t ≤ t * R + ν.real {z : ℂ | R < ‖z‖} := by
  have hs : MeasurableSet {z : ℂ | R < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have hi : Integrable ({z : ℂ | R < ‖z‖}.indicator (1 : ℂ → ℝ)) ν :=
    (integrable_const (1:ℝ)).indicator hs
  refine (mean_le ν ht).trans ?_
  calc ∫ z, clip t ‖z‖ ∂ν ≤ ∫ z, (t * R + {z : ℂ | R < ‖z‖}.indicator (1 : ℂ → ℝ) z) ∂ν := by
        refine integral_mono (integrable_comp ν measurable_norm ht) ((integrable_const _).add hi)
          fun z => ?_
        by_cases h : R < ‖z‖
        · rw [indicator_of_mem (show z ∈ _ from h), Pi.one_apply]
          linarith [clip_le_one t ‖z‖, mul_nonneg ht hR]
        · rw [indicator_of_notMem (show z ∉ _ from h)]
          have h1 : t * ‖z‖ ≤ t * R := mul_le_mul_of_nonneg_left (not_lt.1 h) ht
          have h2 : clip t ‖z‖ ≤ t * ‖z‖ := by unfold clip; rw [abs_norm]; exact min_le_left _ _
          linarith
    _ = t * R + ν.real {z : ℂ | R < ‖z‖} := by
        rw [integral_add (integrable_const _) hi, integral_const, integral_indicator_one hs]
        simp

theorem joint_ge_tail (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) [IsProbabilityMeasure (RadialProjection.law ρ)]
    {t : ℝ} (ht : 0 < t) :
    (RadialProjection.law ρ).real {z : ℂ | 2 / t < ‖z‖} ≤
      2 * joint (projection (RadialProjection.law ρ)) t t := by
  have hs : MeasurableSet {z : ℂ | 2 / t < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  refine le_trans ?_ (joint_ge ρ hρ ht.le)
  rw [← integral_indicator_one hs]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hs)
    (integrable_comp_sq _ measurable_norm (by positivity)) fun z => ?_
  by_cases h : 2 / t < ‖z‖
  · rw [indicator_of_mem (show z ∈ _ from h), Pi.one_apply]
    have : clip (t / 2) ‖z‖ = 1 := by
      unfold clip; rw [abs_norm]; apply min_eq_right
      rw [div_lt_iff₀ ht] at h; linarith
    rw [this]; norm_num
  · rw [indicator_of_notMem (show z ∉ _ from h)]
    have h0 := clip_nonneg (by positivity : 0 ≤ t / 2) ‖z‖
    exact mul_nonneg h0 h0

end MostLikelyDelaunay.CauchyProjection
