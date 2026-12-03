-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

namespace MostLikelyDelaunay.Bridge

noncomputable def testSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private theorem testSign_neg (x : ℝ) : testSign (-x) = -testSign x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [testSign, hx, not_lt.mpr hx.le]
  · simp [hx, testSign]
  · simp [testSign, hx, not_lt.mpr hx.le]

private theorem measurable_testSign : Measurable testSign := by
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

private theorem norm_testSign_le (x : ℝ) : ‖testSign x‖ ≤ 1 := by
  unfold testSign
  split_ifs <;> simp

private def reflectPair : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (-z.1, -z.2)
  invFun z := (-z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.neg.prodMk measurable_snd.neg
  measurable_invFun := measurable_fst.neg.prodMk measurable_snd.neg

private theorem reflectPair_preserves {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    MeasurePreserving reflectPair (μ.prod μ) (μ.prod μ) :=
  hsym.prod hsym

noncomputable def response (μ : Measure ℝ) (a b c : ℝ) (ends : ℝ × ℝ) : ℝ :=
  ∫ priv : ℝ × ℝ, testSign (a * priv.1 + b * ends.1 - c * ends.2 - priv.2) ∂μ.prod μ

theorem bridge_test_ae_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a b c : ℝ) (ends : ℝ × ℝ) :
    ∀ᵐ priv : ℝ × ℝ ∂μ.prod μ, a * priv.1 + b * ends.1 - c * ends.2 - priv.2 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · filter_upwards with u
    filter_upwards [μ.ae_ne (a * u + b * ends.1 - c * ends.2)] with q hq
    exact sub_ne_zero.mpr (Ne.symm hq)
  · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl

theorem response_eq_two_mul_prob_sub_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (a b c : ℝ) (ends : ℝ × ℝ) :
    response μ a b c ends = 2 * (μ.prod μ).real
      {z : ℝ × ℝ | 0 < a * z.1 + b * ends.1 - c * ends.2 - z.2} - 1 := by
  classical
  let f := fun z : ℝ × ℝ => a * z.1 + b * ends.1 - c * ends.2 - z.2
  let s := {z : ℝ × ℝ | 0 < f z}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by dsimp [f]; fun_prop)
  have hi : Integrable (s.indicator (1 : (ℝ × ℝ) → ℝ)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hs
  calc
    response μ a b c ends = ∫ z, 2 * s.indicator (1 : (ℝ × ℝ) → ℝ) z - 1 ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [bridge_test_ae_ne_zero μ a b c ends] with z hz
      change testSign (f z) = _
      change f z ≠ 0 at hz
      rcases lt_or_gt_of_ne hz with h | h
      · have he : z ∉ s := not_lt.mpr h.le
        simp [testSign, he, h, not_lt.mpr h.le]
      · have he : z ∈ s := h
        simp [testSign, he, h]
        ring
    _ = _ := by
      rw [integral_sub (hi.const_mul 2) (integrable_const (1 : ℝ)), integral_const_mul,
        integral_indicator_one hs]
      simp [s, f]

theorem response_odd {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (a b c v w : ℝ) : response μ a b c (-v, -w) = -response μ a b c (v, w) := by
  let f : ℝ × ℝ → ℝ := fun priv => testSign (a * priv.1 + b * (-v) - c * (-w) - priv.2)
  calc
    response μ a b c (-v, -w) = ∫ priv, f (reflectPair priv) ∂μ.prod μ :=
      ((reflectPair_preserves hsym).integral_comp' f).symm
    _ = ∫ priv : ℝ × ℝ, -testSign (a * priv.1 + b * v - c * w - priv.2) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with priv
      change testSign (a * (-priv.1) + b * (-v) - c * (-w) - (-priv.2)) = _
      rw [← testSign_neg]
      congr 1
      ring
    _ = -response μ a b c (v, w) := integral_neg _

theorem integrable_response (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c : ℝ) :
    Integrable (response μ a b c) (μ.prod μ) := by
  have hf : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      testSign (a * z.2.1 + b * z.1.1 - c * z.1.2 - z.2.2)) :=
    measurable_testSign.comp (by fun_prop)
  refine (integrable_const (μ := μ.prod μ) (1 : ℝ)).mono'
    hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with ends
  simpa [response] using
    (norm_integral_le_of_norm_le_const (μ := μ.prod μ)
      (f := fun priv : ℝ × ℝ => testSign (a * priv.1 + b * ends.1 - c * ends.2 - priv.2))
      (C := 1) (Filter.Eventually.of_forall fun priv => norm_testSign_le _))

theorem integral_response_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a b c : ℝ) :
    (∫ ends, response μ a b c ends ∂μ.prod μ) = 0 := by
  have hi := (reflectPair_preserves hsym).integral_comp' (response μ a b c)
  have hodd : (fun ends => response μ a b c (reflectPair ends)) =
      fun ends => -response μ a b c ends := by
    funext ends
    exact response_odd hsym a b c ends.1 ends.2
  rw [show (∫ ends, response μ a b c (reflectPair ends) ∂μ.prod μ) =
      ∫ ends, -response μ a b c ends ∂μ.prod μ from congrArg _ hodd, integral_neg] at hi
  linarith

theorem unmatched_bridge_cancels {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a b c : ℝ)
    {rest : Ω → ℝ} (hrest : Integrable rest ν) :
    Integrable (fun z : (ℝ × ℝ) × Ω => response μ a b c z.1 * rest z.2) ((μ.prod μ).prod ν) ∧
      (∫ z : (ℝ × ℝ) × Ω, response μ a b c z.1 * rest z.2 ∂(μ.prod μ).prod ν) = 0 := by
  constructor
  · exact (integrable_response μ a b c).mul_prod hrest
  · rw [integral_prod_mul, integral_response_zero hsym, zero_mul]

end MostLikelyDelaunay.Bridge
