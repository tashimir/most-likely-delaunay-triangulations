-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.LawsDisk

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.LawsSqrt
open EllipticLaw WitnessGaussian RadialProjection

noncomputable section

def sqrtProfile : ℝ → ℝ := (Ioc 0 1).indicator fun r => 3 / (4 * Real.pi) * r ^ (-(1 / 2 : ℝ))

def sqrtLaw : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (sqrtProfile ‖z‖))

theorem sqrtLaw_eq_law : sqrtLaw = law (fun r => ENNReal.ofReal (sqrtProfile r)) := rfl

theorem measurable_sqrtProfile : Measurable sqrtProfile :=
  (measurable_const.mul (measurable_id'.pow_const _)).indicator measurableSet_Ioc

private theorem measurable_ofReal_rpow (p : ℝ) : Measurable fun r : ℝ => ENNReal.ofReal (r ^ p) :=
  (measurable_id'.pow_const p).ennreal_ofReal

private theorem weighted_eq (r : ℝ) :
    ENNReal.ofReal r * ENNReal.ofReal (sqrtProfile r) = (Ioc 0 1).indicator
      (fun r => ENNReal.ofReal (3 / (4 * Real.pi)) * ENNReal.ofReal (r ^ (1 / 2 : ℝ))) r := by
  classical
  unfold sqrtProfile
  rw [indicator_apply, indicator_apply]
  split_ifs with h
  · have hr : 0 < r := h.1
    have e : r * r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 : ℝ) := by
      have h2 := Real.rpow_add hr (1:ℝ) (-(1 / 2 : ℝ))
      rw [Real.rpow_one, show (1:ℝ) + -(1 / 2) = 1 / 2 by norm_num] at h2
      exact h2.symm
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (p := 3 / (4 * Real.pi)) (by positivity), ← e]
    congr 1
    ring
  · simp

theorem sqrt_mass :
    ∫⁻ r in Ioi 0, ENNReal.ofReal r * ENNReal.ofReal (sqrtProfile r) = ENNReal.ofReal (2 * Real.pi)⁻¹ := by
  simp_rw [weighted_eq]
  rw [setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
    lintegral_const_mul _ (measurable_ofReal_rpow _),
    LawsRadial.lintegral_Ioc_rpow (p := 1 / 2) zero_le_one (by norm_num),
    ← ENNReal.ofReal_mul (p := 3 / (4 * Real.pi)) (by positivity)]
  congr 1
  rw [Real.one_rpow]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

instance isProbability_law : IsProbabilityMeasure (law fun r => ENNReal.ofReal (sqrtProfile r)) :=
  LawsRadial.isProbability_law measurable_sqrtProfile.ennreal_ofReal sqrt_mass

instance : IsProbabilityMeasure sqrtLaw := isProbability_law

private def H : ℝ → ℝ≥0∞ :=
  (Ioc 0 1).indicator fun t => ENNReal.ofReal (3 / (4 * Real.pi) * t ^ (-(1 / 2 : ℝ)))

private theorem measurable_H : Measurable H :=
  ((measurable_const.mul (measurable_id'.pow_const _)).ennreal_ofReal).indicator measurableSet_Ioc

private theorem slice_le (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ENNReal.ofReal (sqrtProfile (radius x y)) ≤ H |y| := by
  have ht : 0 < |y| := abs_pos.2 hy
  have hr : |y| ≤ radius x y := Real.abs_le_sqrt (by linarith [sq_nonneg x])
  have hr0 : 0 < radius x y := ht.trans_le hr
  unfold sqrtProfile H
  by_cases h1 : radius x y ≤ 1
  · rw [indicator_of_mem (show radius x y ∈ Ioc 0 1 from ⟨hr0, h1⟩),
      indicator_of_mem (show |y| ∈ Ioc 0 1 from ⟨ht, hr.trans h1⟩)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht hr (by norm_num)) (by positivity))
  · rw [indicator_of_notMem (fun h => h1 h.2), ENNReal.ofReal_zero]
    exact zero_le

theorem lintegral_even {F : ℝ → ℝ≥0∞} (hF : Measurable F) (even : ∀ y, F (-y) = F y) :
    ∫⁻ y, F y = 2 * ∫⁻ y in Ioi 0, F y := by
  have split := lintegral_add_compl (μ := volume) F (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))
  rw [compl_Ioi] at split
  have mirror := ((LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving).setLIntegral_comp_preimage
    (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hF
  have pre : (fun y : ℝ => -y) ⁻¹' Ioi 0 = Iio 0 := by
    ext y; change 0 < -y ↔ y < 0; constructor <;> intro h <;> linarith
  change (∫⁻ y in (fun y : ℝ => -y) ⁻¹' Ioi 0, F (-y)) = _ at mirror
  rw [pre] at mirror
  simp only [even] at mirror
  rw [← split, ← setLIntegral_congr Iio_ae_eq_Iic, mirror, two_mul]

theorem density_le (x : ℝ) :
    RadialProjection.density (fun r => ENNReal.ofReal (sqrtProfile r)) x ≤ ENNReal.ofReal (3 / Real.pi) := by
  have ne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  have hFm : Measurable fun y : ℝ => H |y| := measurable_H.comp continuous_abs.measurable
  have c0 : (0:ℝ) ≤ 3 / (4 * Real.pi) := by positivity
  calc RadialProjection.density (fun r => ENNReal.ofReal (sqrtProfile r)) x
      = ∫⁻ y, ENNReal.ofReal (sqrtProfile (radius x y)) := rfl
    _ ≤ ∫⁻ y, H |y| := lintegral_mono_ae (ne.mono fun y hy => slice_le x hy)
    _ = 2 * ∫⁻ y in Ioi 0, H |y| := lintegral_even hFm (fun y => by rw [abs_neg])
    _ = 2 * ∫⁻ y in Ioi 0, H y := by
        congr 1
        exact setLIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [abs_of_pos hy])
    _ = 2 * ∫⁻ y in Ioc 0 1, ENNReal.ofReal (3 / (4 * Real.pi) * y ^ (-(1 / 2 : ℝ))) := by
        rw [H, setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
    _ = ENNReal.ofReal (3 / Real.pi) := by
        simp_rw [ENNReal.ofReal_mul c0]
        rw [lintegral_const_mul _ (measurable_ofReal_rpow _),
          LawsRadial.lintegral_Ioc_rpow (p := -(1 / 2)) zero_le_one (by norm_num),
          ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [Real.one_rpow, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
        have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

theorem sqrtLaw_projection :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 3 / Real.pi) ∧
      projection sqrtLaw = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
  have mρ : Measurable fun r => ENNReal.ofReal (sqrtProfile r) := measurable_sqrtProfile.ennreal_ofReal
  have top (x : ℝ) : RadialProjection.density (fun r => ENNReal.ofReal (sqrtProfile r)) x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (density_le x)
  refine ⟨fun x => (RadialProjection.density (fun r => ENNReal.ofReal (sqrtProfile r)) x).toReal,
    (density_measurable mρ).ennreal_toReal, fun x => ⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (density_le x)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  · rw [sqrtLaw_eq_law, LawsRadial.projection_law mρ]
    congr 1
    funext x
    exact (ENNReal.ofReal_toReal (top x)).symm

theorem sqrtLaw_tailLaw : LogConfinement.TailLaw (LogConfinement.tail sqrtLaw norm) := by
  rw [sqrtLaw_eq_law]
  exact LawsRadial.tail_of_support (ρ := fun r => ENNReal.ofReal (sqrtProfile r))
    measurable_sqrtProfile.ennreal_ofReal zero_le_one (fun r hr => by
      unfold sqrtProfile
      rw [indicator_of_notMem (fun h => absurd h.2 (not_le.2 hr)), ENNReal.ofReal_zero])

theorem sqrtLaw_elliptic : EllipticHypotheses sqrtLaw := by
  have tail := sqrtLaw_tailLaw
  rw [sqrtLaw_eq_law] at tail ⊢
  exact LawsRadial.elliptic_of_law (ρ := fun r => ENNReal.ofReal (sqrtProfile r))
    measurable_sqrtProfile.ennreal_ofReal ENNReal.ofReal_ne_top density_le tail

theorem sqrtLaw_closedBall {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    sqrtLaw {z : ℂ | ‖z‖ ≤ ε} = ENNReal.ofReal (ε ^ (3 / 2 : ℝ)) := by
  rw [sqrtLaw_eq_law, LawsRadial.law_inside measurable_sqrtProfile.ennreal_ofReal ε]
  simp_rw [weighted_eq]
  rw [setLIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (Ioc_subset_Ioc_right h1),
    lintegral_const_mul _ (measurable_ofReal_rpow _),
    LawsRadial.lintegral_Ioc_rpow (p := 1 / 2) h0 (by norm_num),
    ← ENNReal.ofReal_mul (p := 3 / (4 * Real.pi)) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem sqrtLaw_unbounded :
    ¬ ∃ (f : ℂ → ℝ) (K : ℝ), (∀ z, f z ≤ K) ∧
      sqrtLaw = volume.withDensity (fun z => ENNReal.ofReal (f z)) := by
  rintro ⟨f, K, hK, hf⟩
  have hπ := Real.pi_pos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (Real.pi * (|K| + 1) + 1) := ⟨_, rfl⟩
  have hD : 1 ≤ Real.pi * (|K| + 1) + 1 := by
    have := mul_nonneg hπ.le (by positivity : (0:ℝ) ≤ |K| + 1)
    linarith
  have hD0 : Real.pi * (|K| + 1) + 1 ≠ 0 := by positivity
  have δpos : 0 < δ := by rw [hδ]; positivity
  have hπδ : δ * (Real.pi * (|K| + 1) + 1) = 1 := by
    rw [hδ]; field_simp
  have δle : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    exact hD
  have ε0 : 0 ≤ δ ^ 2 := by positivity
  have ε1 : δ ^ 2 ≤ 1 := by nlinarith [δle, δpos]
  have B : MeasurableSet {z : ℂ | ‖z‖ ≤ δ ^ 2} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have area : volume {z : ℂ | ‖z‖ ≤ δ ^ 2} = ENNReal.ofReal (Real.pi * (δ ^ 2) ^ 2) := by
    have e : {z : ℂ | ‖z‖ ≤ δ ^ 2} = Metric.closedBall 0 (δ ^ 2) := by
      ext z; rw [mem_closedBall_zero_iff]; rfl
    rw [e, LawsDisk.volume_closedBall ε0]
  have upper : sqrtLaw {z : ℂ | ‖z‖ ≤ δ ^ 2} ≤ ENNReal.ofReal (Real.pi * (δ ^ 2) ^ 2 * K) := by
    rw [hf, withDensity_apply _ B]
    calc ∫⁻ z in {z : ℂ | ‖z‖ ≤ δ ^ 2}, ENNReal.ofReal (f z)
        ≤ ∫⁻ _ in {z : ℂ | ‖z‖ ≤ δ ^ 2}, ENNReal.ofReal K :=
          lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hK z))
      _ = ENNReal.ofReal (Real.pi * (δ ^ 2) ^ 2 * K) := by
          rw [setLIntegral_const, area, mul_comm (ENNReal.ofReal K), ← ENNReal.ofReal_mul (by positivity)]
  rw [sqrtLaw_closedBall ε0 ε1] at upper
  have e3 : (δ ^ 2) ^ (3 / 2 : ℝ) = δ ^ 3 := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul δpos.le, ← Real.rpow_natCast δ 3]
    norm_num
  rw [e3] at upper
  have key : δ ^ 3 ≤ Real.pi * (δ ^ 2) ^ 2 * K := by
    rcases (ENNReal.ofReal_le_ofReal_iff').1 upper with h | h
    · exact h
    · exact absurd h (not_le.2 (by positivity))
  have k1 : Real.pi * δ * |K| < 1 := by nlinarith [mul_pos hπ δpos]
  have k2 : Real.pi * (δ ^ 2) ^ 2 * K ≤ δ ^ 3 * (Real.pi * δ * |K|) := by
    have hk : K ≤ |K| := le_abs_self K
    have hp : 0 ≤ Real.pi * δ ^ 4 := by positivity
    nlinarith [mul_nonneg hp (sub_nonneg.2 hk)]
  have k3 : δ ^ 3 * (Real.pi * δ * |K|) < δ ^ 3 := mul_lt_of_lt_one_right (by positivity) k1
  linarith

end

end MostLikelyDelaunay.LawsSqrt
