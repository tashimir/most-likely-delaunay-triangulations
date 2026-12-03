-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.LocalDensityResponse
import MostLikelyDelaunay.FieldResponse

open MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.BiasCalibration

open CellTests FieldResponse LocalMeans LocalDensityResponse
variable {ι : Type*} [Fintype ι]

def residual (g : LinearCycle ι) (d : ι) (x : CycleNoise ι) := x.2 d - base g d x.1

omit [Fintype ι] in
private theorem measurable_residual (g : LinearCycle ι) (d : ι) : Measurable (residual g d) := by
  unfold residual base; fun_prop

noncomputable def zeroLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι) (d : ι) :=
  (cycleNoiseLaw μ ι).map (residual g d)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι) (d : ι) :
    IsProbabilityMeasure (zeroLaw μ g d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_residual g d).aemeasurable).2 inferInstance

theorem bias_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι) (d : ι)
    [NullSingletonClass (zeroLaw μ g d)] (θ : ℝ) :
    bias μ g d θ = 2*cdf (zeroLaw μ g d) θ - 1 := by
  have hm : Measurable (fun v => Bridge.testSign (θ-v)) :=
    measurable_testSign.comp (measurable_const.sub measurable_id)
  rw [← integral_cell_eq_cdf]
  unfold zeroLaw
  rw [integral_map (measurable_residual g d).aemeasurable hm.aestronglyMeasurable]
  unfold bias
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  unfold residual
  ring

theorem bias_odd (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : LinearCycle ι) (d : ι) (θ : ℝ) :
    bias μ g d (-θ) = -bias μ g d θ := by
  rw [← integral_window_eq_bias μ hsym g d (-θ), ← integral_window_eq_bias μ hsym g d θ, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  simp [window, sub_eq_add_neg]

theorem bias_monotone (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : LinearCycle ι) (d : ι) [NullSingletonClass (zeroLaw μ g d)] :
    Monotone (bias μ g d) := by
  intro u v huv
  rw [bias_eq_cdf, bias_eq_cdf]
  have h := measureReal_mono (μ := zeroLaw μ g d) (Set.Iic_subset_Iic.mpr huv)
  unfold cdf
  linarith

theorem bias_lipschitz (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : LinearCycle ι) (d : ι) {J r G : ℝ} (W : Window (zeroLaw μ g d) J r G)
    (u v : ℝ) : |bias μ g d u - bias μ g d v| ≤ 2*G*|u-v| := by
  let _ := atomless W
  rw [bias_eq_cdf, bias_eq_cdf, show 2 * cdf (zeroLaw μ g d) u - 1 - (2 * cdf (zeroLaw μ g d) v - 1) =
    2*(cdf (zeroLaw μ g d) u - cdf (zeroLaw μ g d) v) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left
    (Truncation.cdf_lipschitz_of_density _ W.cap_nonneg W.density W.law W.cap u v) (by norm_num)).trans_eq (by ring)

theorem near_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : LinearCycle ι) (d : ι)
    {J r G : ℝ} (W : Window (zeroLaw μ g d) J r G) {θ : ℝ} (hθ : 0 ≤ θ) (hr : θ ≤ r) :
    11*J/6*θ ≤ bias μ g d θ ∧ bias μ g d θ ≤ 13*J/6*θ := by
  let S := Set.Icc (-θ) θ
  have hmass := mass_bounds W S measurableSet_Icc (fun x hx => (abs_le.mpr hx).trans hr)
    (by rw [show S = Set.Icc (-θ) θ from rfl, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hvol : volume.real S = 2*θ := by
    rw [measureReal_def, show S = Set.Icc (-θ) θ from rfl,Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hval : bias μ g d θ = (zeroLaw μ g d).real S := by
    rcases eq_or_lt_of_le hθ with rfl | hpos
    · have hodd := bias_odd μ hsym g d 0
      rw [neg_zero] at hodd
      have hz : bias μ g d 0 = 0 := by linarith only [hodd]
      let _ := atomless W
      simp [S,hz,measureReal_def]
    · rw [bias_eq_signed_strip μ hsym g d θ, abs_of_pos hpos,
        show Bridge.testSign θ = 1 by simp [Bridge.testSign,hpos], one_mul]
      unfold zeroLaw
      rw [map_measureReal_apply (measurable_residual g d) measurableSet_Icc]
      congr 1
      ext x
      change |base g d x.1 - x.2 d| ≤ θ ↔ -θ ≤ residual g d x ∧ residual g d x ≤ θ
      rw [abs_le]
      unfold residual
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [hvol,← hval] at hmass
  constructor <;> linarith [hmass.1, hmass.2]

theorem ratio (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : LinearCycle ι) (d : ι)
    {J r G : ℝ} (W : Window (zeroLaw μ g d) J r G) {θ : ℝ} (hθ : 0 ≤ θ) (hr : θ ≤ 4*r/5) :
    bias μ g d (5*θ/4) ≤ 3/2*bias μ g d θ := by
  have h1 := (near_bounds μ hsym g d W hθ (by linarith [W.radius_pos])).1
  have h2 := (near_bounds μ hsym g d W (by positivity : 0 ≤ 5*θ/4) (by linarith)).2
  have hJ := mul_nonneg W.J_pos.le hθ
  nlinarith only [h1,h2,hJ]

end MostLikelyDelaunay.BiasCalibration
