-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.BridgeTerms

open MeasureTheory

namespace MostLikelyDelaunay.LocalMeans

noncomputable def cdf (μ : Measure ℝ) (d : ℝ) : ℝ := μ.real (Set.Iic d)

theorem measurable_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (cdf μ) := by
  apply Monotone.measurable
  intro x y hxy
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

theorem cdf_mem_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ) :
    0 ≤ cdf μ d ∧ cdf μ d ≤ 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  simp [cdf]

theorem measurable_testSign : Measurable Bridge.testSign :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

theorem norm_testSign_le_one (w : ℝ) : ‖Bridge.testSign w‖ ≤ 1 := by
  unfold Bridge.testSign
  split_ifs <;> simp

theorem integral_cell_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (d : ℝ) : (∫ z, Bridge.testSign (d - z) ∂μ) = 2 * cdf μ d - 1 := by
  classical
  have hi : Integrable ((Set.Iic d).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  calc
    _ = ∫ z, 2 * (Set.Iic d).indicator (1 : ℝ → ℝ) z - 1 ∂μ := by
      apply integral_congr_ae
      filter_upwards [μ.ae_ne d] with z hz
      rcases lt_or_gt_of_ne hz with h | h
      · have hz' : z ∈ Set.Iic d := h.le
        simp [Bridge.testSign, sub_pos.mpr h, hz']
        ring
      · have hz' : z ∉ Set.Iic d := not_le.mpr h
        simp [Bridge.testSign, sub_neg.mpr h, not_lt.mpr (sub_nonpos.mpr h.le), hz']
    _ = _ := by
      rw [integral_sub (hi.const_mul 2) (integrable_const (1 : ℝ)), integral_const_mul,
        integral_indicator_one measurableSet_Iic]
      simp [cdf]

theorem integral_cell_eq_main_add_correction {ι : Type*}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (pred : ι → ι) (a b c θ : ι → ℝ) (i : ι) (u : ι → ℝ) (v : ℝ) :
    (∫ z, Bridge.testSign ((a i * u i + b i * u (pred i) + c i * v + θ i) - z) ∂μ) =
      BridgeTerms.mainPart (cdf μ) a i u + BridgeTerms.correction (cdf μ) pred a b c θ i u v := by
  rw [integral_cell_eq_cdf]
  unfold BridgeTerms.correction
  ring

end MostLikelyDelaunay.LocalMeans
