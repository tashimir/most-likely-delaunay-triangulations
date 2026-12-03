-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.CauchyProjection
import MostLikelyDelaunay.LawsCauchy
import MostLikelyDelaunay.HeavyTailsRadial

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.CauchySeparation
open Truncation EllipticLaw CauchyProjection

theorem sq_rpow_neg_half {x : ℝ} (hx : 0 < x) : (x ^ 2) ^ (-(1/2 : ℝ)) = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num; exact Real.rpow_neg_one x

open LawsCauchy in

theorem cauchy_sq_le {t : ℝ} (ht : 0 < t) :
    ∫ z, clip t ‖z‖ * clip t ‖z‖ ∂cauchy ≤ 2 * t := by
  have nn : ∀ z : ℂ, 0 ≤ clip t ‖z‖ * clip t ‖z‖ := fun z =>
    mul_nonneg (clip_nonneg ht.le _) (clip_nonneg ht.le _)
  have mf : Measurable fun z : ℂ => clip t ‖z‖ * clip t ‖z‖ :=
    ((measurable_clip t).comp measurable_norm).mul ((measurable_clip t).comp measurable_norm)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) mf.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt cauchy (ae_of_all _ nn) mf.aemeasurable,
    HeavyTailsRadial.setLIntegral_Ioi_split _ zero_le_one]
  apply ENNReal.toReal_le_of_le_ofReal (by linarith)
  have hi : ∫⁻ u in Ioi (1:ℝ), cauchy {z : ℂ | u < clip t ‖z‖ * clip t ‖z‖} = 0 := by
    apply le_antisymm _ zero_le
    calc ∫⁻ u in Ioi (1:ℝ), cauchy {z : ℂ | u < clip t ‖z‖ * clip t ‖z‖}
        ≤ ∫⁻ u in Ioi (1:ℝ), 0 := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          have : {z : ℂ | u < clip t ‖z‖ * clip t ‖z‖} = ∅ := by
            ext z
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            have h0 := clip_nonneg ht.le ‖z‖
            have h1 := clip_le_one t ‖z‖
            have hu' : (1:ℝ) < u := hu
            nlinarith
          rw [this, measure_empty]
      _ = 0 := lintegral_zero
  rw [hi, add_zero]
  calc ∫⁻ u in Ioc (0:ℝ) 1, cauchy {z : ℂ | u < clip t ‖z‖ * clip t ‖z‖}
      ≤ ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal t * ENNReal.ofReal (u ^ (-(1/2:ℝ))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        have hu0 : 0 < u := hu.1
        have hsq : 0 < √u := Real.sqrt_pos.2 hu0
        have sub : {z : ℂ | u < clip t ‖z‖ * clip t ‖z‖} ⊆ {z : ℂ | √u / t < ‖z‖} := by
          intro z hz
          simp only [mem_ofPred_eq] at hz ⊢
          have h0 := clip_nonneg ht.le ‖z‖
          have hc : clip t ‖z‖ ≤ t * ‖z‖ := by
            unfold clip; rw [abs_norm]; exact min_le_left _ _
          have hpos : 0 < clip t ‖z‖ := by
            by_contra h; have h' := not_lt.1 h; nlinarith
          have : √u < clip t ‖z‖ := (Real.sqrt_lt' hpos).2 (by nlinarith)
          rw [div_lt_iff₀ ht]; linarith
        refine (measure_mono sub).trans ?_
        rw [cauchy_outside (by positivity), ← ENNReal.ofReal_mul ht.le]
        apply ENNReal.ofReal_le_ofReal
        have hx : 0 < √u / t := by positivity
        calc (1 + (√u / t) ^ 2) ^ (-(1/2:ℝ)) ≤ ((√u / t) ^ 2) ^ (-(1/2:ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
          _ = t * u ^ (-(1/2:ℝ)) := by
              rw [sq_rpow_neg_half hx, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow, inv_div,
                div_eq_mul_inv]
    _ = ENNReal.ofReal (2 * t) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          LawsRadial.lintegral_Ioc_rpow zero_le_one (by norm_num), ← ENNReal.ofReal_mul ht.le]
        congr 1; norm_num; ring

open LawsCauchy in

theorem cauchy_clip_ge {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s / 2 * Real.log s⁻¹ ≤ ∫ z, clip s ‖z‖ ∂cauchy := by
  have nn : ∀ z : ℂ, 0 ≤ clip s ‖z‖ := fun z => clip_nonneg hs.le _
  have mf : Measurable fun z : ℂ => clip s ‖z‖ := (measurable_clip s).comp measurable_norm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) mf.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt cauchy (ae_of_all _ nn) mf.aemeasurable]
  have fin : ∫⁻ u in Ioi (0:ℝ), cauchy {z : ℂ | u < clip s ‖z‖} ≠ ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt cauchy (ae_of_all _ nn) mf.aemeasurable]
    refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂cauchy) (by simp) (lintegral_mono fun z => ?_)
    rw [ENNReal.ofReal_le_one]; exact clip_le_one _ _
  rw [← ENNReal.ofReal_le_iff_le_toReal fin]
  have ii : IntegrableOn (fun u : ℝ => s / 2 * u⁻¹) (Ioc s 1) := by
    have h := (intervalIntegrable_inv_iff (a := s) (b := 1)).2 (Or.inr (by
      rw [Set.uIcc_of_le hs1]; intro h; linarith [h.1]))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs1).1 (h.const_mul (s / 2))
  have nnu : 0 ≤ᵐ[volume.restrict (Ioc s 1)] fun u : ℝ => s / 2 * u⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      mul_nonneg (by linarith) (inv_nonneg.2 (by linarith [hu.1]))
  have val : ∫ u in Ioc s 1, s / 2 * u⁻¹ = s / 2 * Real.log s⁻¹ := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hs1, integral_inv_of_pos hs one_pos,
      one_div]
  calc ENNReal.ofReal (s / 2 * Real.log s⁻¹)
      = ∫⁻ u in Ioc s 1, ENNReal.ofReal (s / 2 * u⁻¹) := by
        rw [← val, ofReal_integral_eq_lintegral_ofReal ii nnu]
    _ = ∫⁻ u in Ioo s 1, ENNReal.ofReal (s / 2 * u⁻¹) := setLIntegral_congr Ioo_ae_eq_Ioc.symm
    _ ≤ ∫⁻ u in Ioo s 1, cauchy {z : ℂ | u < clip s ‖z‖} := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := hs.trans hu.1
        have sub : {z : ℂ | u / s < ‖z‖} ⊆ {z : ℂ | u < clip s ‖z‖} := by
          intro z hz
          simp only [mem_ofPred_eq] at hz ⊢
          rw [div_lt_iff₀ hs] at hz
          unfold clip; rw [abs_norm]
          exact lt_min (by linarith) hu.2
        refine le_trans ?_ (measure_mono sub)
        rw [cauchy_outside (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hx : 0 < 2 * u / s := by positivity
        have hus : 1 ≤ u / s := by rw [le_div_iff₀ hs]; linarith [hu.1]
        calc s / 2 * u⁻¹ = (2 * u / s)⁻¹ := by field_simp
          _ = ((2 * u / s) ^ 2) ^ (-(1/2:ℝ)) := (sq_rpow_neg_half hx).symm
          _ ≤ (1 + (u / s) ^ 2) ^ (-(1/2:ℝ)) := by
              apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
              have : 2 * u / s = 2 * (u / s) := by ring
              rw [this]; nlinarith
    _ ≤ ∫⁻ u in Ioi 0, cauchy {z : ℂ | u < clip s ‖z‖} :=
        lintegral_mono_set (fun u hu => (hs.trans hu.1 : (0:ℝ) < u))

section CauchyMain
open LawsCauchy

theorem cauchy_joint_le {t : ℝ} (ht : 0 < t) : joint (projection cauchy) t t ≤ 2 * t :=
  (joint_le cauchy ht.le).trans (cauchy_sq_le ht)

theorem cauchy_mean_ge {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    t / 8 * Real.log (2 / t) ≤ mean (projection cauchy) t := by
  have h1 := cauchy_clip_ge (s := t / 2) (by positivity) (by linarith)
  have : IsProbabilityMeasure (RadialProjection.law fun r => ENNReal.ofReal (profile r)) :=
    (inferInstance : IsProbabilityMeasure cauchy)
  have h2 : ∫ z, clip (t / 2) ‖z‖ ∂cauchy ≤ 2 * mean (projection cauchy) t :=
    mean_ge (fun r => ENNReal.ofReal (profile r)) measurable_profile.ennreal_ofReal ht.le
  rw [inv_div] at h1
  linarith

theorem cauchy_separation {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    joint (projection cauchy) t t * Real.log t⁻¹ ≤ 16 * mean (projection cauchy) t := by
  have hj := cauchy_joint_le ht
  have hm := cauchy_mean_ge ht (by linarith)
  have hl : 0 ≤ Real.log t⁻¹ := Real.log_nonneg ((one_le_inv₀ ht).2 ht1)
  have hl2 : Real.log t⁻¹ ≤ Real.log (2 / t) := by
    apply Real.log_le_log (inv_pos.2 ht)
    rw [div_eq_mul_inv]; linarith [inv_pos.2 ht]
  calc joint (projection cauchy) t t * Real.log t⁻¹ ≤ 2 * t * Real.log t⁻¹ :=
        mul_le_mul_of_nonneg_right hj hl
    _ ≤ 16 * (t / 8 * Real.log (2 / t)) := by nlinarith
    _ ≤ 16 * mean (projection cauchy) t := by linarith

theorem cauchy_ratio_tendsto :
    Tendsto (fun t => joint (projection cauchy) t t / mean (projection cauchy) t) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ => Real.log t⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hup : Tendsto (fun t : ℝ => 16 / Real.log t⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht
    exact div_nonneg (joint_nonneg _ ht.1.le ht.1.le) (mean_nonneg _ ht.1.le)
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht
    have hl : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht.1).2 ht.2)
    have hl2 : 0 < Real.log (2 / t) := Real.log_pos (by rw [lt_div_iff₀ ht.1]; linarith [ht.2])
    have hm : 0 < mean (projection cauchy) t :=
      lt_of_lt_of_le (by have := ht.1; positivity) (cauchy_mean_ge ht.1 (by linarith [ht.2]))
    rw [div_le_div_iff₀ hm hl]; linarith [cauchy_separation ht.1 ht.2.le]

end CauchyMain

end MostLikelyDelaunay.CauchySeparation
