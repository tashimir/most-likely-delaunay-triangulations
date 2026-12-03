-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.Truncation
import MostLikelyDelaunay.CycleCoefficient

open MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.LocalDensityResponse

open LocalMeans Truncation

structure Window (ν : Measure ℝ) (J r G : ℝ) where
  density : ℝ → ℝ≥0∞
  measurable : Measurable density
  law : ν = volume.withDensity density
  J_pos : 0 < J
  radius_pos : 0 < r
  cap_nonneg : 0 ≤ G
  cap : ∀ᵐ x ∂(volume : Measure ℝ), density x ≤ ENNReal.ofReal G
  near : ∀ᵐ x ∂(volume : Measure ℝ), |x| ≤ r →
    ENNReal.ofReal (11*J/12) ≤ density x ∧ density x ≤ ENNReal.ofReal (13*J/12)

theorem atomless {ν : Measure ℝ} {J r G : ℝ} (W : Window ν J r G) : NullSingletonClass ν := by
  rw [W.law]
  exact ⟨fun x => withDensity_absolutelyContinuous volume W.density (measure_singleton x)⟩

theorem mass_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν] {J r G : ℝ} (W : Window ν J r G)
    (S : Set ℝ) (hS : MeasurableSet S) (hwin : ∀ x ∈ S, |x| ≤ r) (hfin : volume S ≠ ⊤) :
    11*J/12 * volume.real S ≤ ν.real S ∧ ν.real S ≤ 13*J/12 * volume.real S := by
  have lo : ENNReal.ofReal (11*J/12) * volume S ≤ ν S := by
    rw [W.law, withDensity_apply _ hS, ← setLIntegral_const]
    apply setLIntegral_mono_ae' hS
    filter_upwards [W.near] with x hx
    exact fun hm => (hx (hwin x hm)).1
  have hi : ν S ≤ ENNReal.ofReal (13*J/12) * volume S := by
    rw [W.law, withDensity_apply _ hS, ← setLIntegral_const]
    apply setLIntegral_mono_ae' hS
    filter_upwards [W.near] with x hx
    exact fun hm => (hx (hwin x hm)).2
  have hJ := W.J_pos
  constructor
  · simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 11*J/12)]
      using ENNReal.toReal_mono (measure_ne_top ν S) lo
  · simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 13*J/12)]
      using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hi

theorem response_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν] {J r G : ℝ}
    (W : Window ν J r G) (hsym : MeasurePreserving (fun x : ℝ => -x) ν ν)
    {C₀ t c y : ℝ} (hC : 0 < C₀) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hc1 : t/C₀ ≤ c) (hc2 : c ≤ C₀*t) :
    (11*J/12 * min r (1/C₀)) * min (t*y) 1 ≤ ν.real (Set.Iio (c*y)) - 1/2 ∧
    ν.real (Set.Iio (c*y)) - 1/2 ≤ max 1 (C₀*G) * min (t*y) 1 := by
  let _ := atomless W
  have h0 := Parity.cdf_neg ν hsym 0
  rw [neg_zero] at h0
  have half : cdf ν 0 = 1/2 := by linarith
  have mono : Monotone (cdf ν) := fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  let x := c*y
  let z := min x r
  have hc : 0 ≤ c := (div_nonneg ht hC.le).trans hc1
  have hx : 0 ≤ x := mul_nonneg hc hy
  have hz : 0 ≤ z := le_min hx W.radius_pos.le
  have hzx : z ≤ x := min_le_left ..
  have hzr : z ≤ r := min_le_right ..
  have he0 : Set.Iic z \ Set.Iic 0 = Set.Ioc 0 z := by
    ext i; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le, and_comm]
  have mass : ν.real (Set.Ioc 0 z) = cdf ν z - cdf ν 0 := by
    rw [← he0]
    exact measureReal_sdiff (Set.Iic_subset_Iic.mpr hz) measurableSet_Iic
  have hvol : volume.real (Set.Ioc 0 z) = z := by simp [measureReal_def,Real.volume_Ioc, ENNReal.toReal_ofReal hz]
  have hlow := (mass_bounds W _ measurableSet_Ioc
    (fun i hi => by rw [abs_of_pos hi.1]; exact hi.2.trans hzr)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).1
  rw [hvol,mass,half] at hlow
  have hgain : min r (1/C₀) * min (t*y) 1 ≤ z := by
    have hn := le_min W.radius_pos.le (div_nonneg zero_le_one hC.le)
    have hty : 0 ≤ min (t*y) 1 := le_min (mul_nonneg ht hy) zero_le_one
    apply le_min
    · calc
        _ ≤ (1/C₀)*(t*y) := mul_le_mul (min_le_right ..) (min_le_left ..) hty (div_nonneg zero_le_one hC.le)
        _ = (t/C₀)*y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc1 hy
    · calc
        _ ≤ min r (1/C₀)*1 := mul_le_mul_of_nonneg_left (min_le_right ..) hn
        _ ≤ r := by rw [mul_one]; exact min_le_left ..
  rw [measureReal_congr (μ := ν) Iio_ae_eq_Iic]
  change _ ≤ cdf ν x - 1/2 ∧ cdf ν x - 1/2 ≤ _
  have hJ := W.J_pos
  have hG := W.cap_nonneg
  have lip := Truncation.cdf_lipschitz_of_density ν hG W.density W.law W.cap x 0
  rw [half,sub_zero,abs_of_nonneg hx] at lip
  constructor
  · rw [mul_assoc]
    exact ((mul_le_mul_of_nonneg_left hgain (by positivity)).trans hlow).trans (sub_le_sub_right (mono hzx) _)
  · have hconst : 0 ≤ max 1 (C₀*G) := zero_le_one.trans (le_max_left ..)
    rw [mul_min_of_nonneg _ _ hconst]
    apply le_min
    · calc
        _ ≤ G*(c*y) := (le_abs_self _).trans lip
        _ ≤ G*((C₀*t)*y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hy) hG
        _ = (C₀*G)*(t*y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg ht hy)
    · rw [mul_one]
      exact (show cdf ν x - 1/2 ≤ 1 by linarith [(cdf_mem_unit ν x).2]).trans (le_max_left ..)

noncomputable def residualLaw (μ : Measure ℝ) (a c : ℝ) : Measure ℝ :=
  ((μ.prod μ).prod μ).map (fun r : (ℝ × ℝ) × ℝ => r.2-a*r.1.1-c*r.1.2)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (a c : ℝ) : IsProbabilityMeasure (residualLaw μ a c) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun r : (ℝ × ℝ) × ℝ => r.2-a*r.1.1-c*r.1.2) _)).2 inferInstance

theorem residual_symmetric (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a c : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (residualLaw μ a c) (residualLaw μ a c) := by
  let v := fun r : (ℝ × ℝ) × ℝ => r.2-a*r.1.1-c*r.1.2
  let flip := Prod.map (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)) (fun x : ℝ => -x)
  have hv : Measurable v := by dsimp [v]; fun_prop
  have hf : MeasurePreserving flip ((μ.prod μ).prod μ) ((μ.prod μ).prod μ) := (hsym.prod hsym).prod hsym
  refine ⟨measurable_neg, ?_⟩
  change (((μ.prod μ).prod μ).map v).map (fun x : ℝ => -x) = ((μ.prod μ).prod μ).map v
  rw [Measure.map_map measurable_neg hv]
  have he : (fun x : ℝ => -x) ∘ v = v ∘ flip := by
    funext r
    change -(r.2-a*r.1.1-c*r.1.2) = -r.2-a*(-r.1.1)-c*(-r.1.2)
    ring
  rw [he, ← Measure.map_map hv hf.measurable, hf.map_eq]

theorem projected_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a c : ℝ)
    {J r G : ℝ} (W : Window (residualLaw μ a c) J r G) {C₀ t b y : ℝ}
    (hC : 0 < C₀) (ht : 0 ≤ t) (hy : 0 ≤ y) (hb1 : t/C₀ ≤ b) (hb2 : b ≤ C₀*t) :
    (11*J/12 * min r (1/C₀)) * min (t*y) 1 ≤ CycleCoefficient.below μ a c (b*y)-1/2 ∧
    CycleCoefficient.below μ a c (b*y)-1/2 ≤ max 1 (C₀*G) * min (t*y) 1 := by
  have h := response_bounds W (residual_symmetric μ hsym a c) hC ht hy hb1 hb2
  unfold residualLaw at h
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iio] at h
  exact h

end MostLikelyDelaunay.LocalDensityResponse
