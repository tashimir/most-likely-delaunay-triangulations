-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ScalarWeights

open MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.PaperConstants

theorem window_constant {ν : Measure ℝ} [IsProbabilityMeasure ν] {J r G C₀ : ℝ}
    (W : LocalDensityResponse.Window ν J r G) (hC : 2 ≤ C₀) :
    0 < 11*J/12*min r (1/C₀) ∧ 11*J/12*min r (1/C₀) ≤ 1/2 ∧
      11*J/12*min r (1/C₀) ≤ J/2 := by
  have hr := W.radius_pos
  have hJ := W.J_pos
  have hcp : 0 < C₀ := by linarith
  let S := Set.Icc (-r) r
  have hmass := (LocalDensityResponse.mass_bounds W S measurableSet_Icc
    (fun x hx => abs_le.mpr hx)
    (by rw [show S = Set.Icc (-r) r from rfl, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).1
  have hvol : volume.real S = 2*r := by
    rw [measureReal_def,show S = Set.Icc (-r) r from rfl,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hvol] at hmass
  have upper := hmass.trans measureReal_le_one
  have hlow : 0 < 11*J/12 := by positivity
  have reciprocal : 1/C₀ ≤ 1/2 := (div_le_iff₀ hcp).2 (by linarith)
  refine ⟨mul_pos hlow (lt_min hr (by positivity)),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) hlow.le).trans (by linarith)
  · exact (mul_le_mul_of_nonneg_left ((min_le_right ..).trans reciprocal) hlow.le).trans (by linarith)

theorem from_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ} {G C₀ : ℝ}
    (gm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hcap : ∀ x, f x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hC : 2 ≤ C₀) :
    let J := ∫ x, f x ∂μ
    ∃ r t₁ : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < t₁ ∧ t₁ < 1/4 ∧ UniformWeights.Bounds μ C₀ J r G t₁ ∧
      0 < 11*J/12*min r (1/C₀) ∧ 11*J/12*min r (1/C₀) ≤ 1/2 ∧ 11*J/12*min r (1/C₀) ≤ J/2 := by
  obtain ⟨r,hr,hr',win⟩ := UniformDensity.uniform_window μ gm h0 hcap hlaw
  let _ : NullSingletonClass μ := by
    rw [hlaw]; exact ⟨fun x => withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  have hG := (h0 0).trans (hcap 0)
  have dom := DensityNormalization.domination μ f hlaw hcap
  have lip : LipschitzWith ⟨G,hG⟩ (LocalMeans.cdf μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, Real.dist_eq]
    exact Truncation.cdf_lipschitz_of_domination μ hG dom u v
  obtain ⟨t,ht,ht',B⟩ := UniformWeights.of_windows μ hsym lip.continuous (by linarith : 0 < C₀) hr win
  let _ : IsProbabilityMeasure (WeightInstances.affineLaw μ 1 0 0) := by
    unfold WeightInstances.affineLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  obtain ⟨W⟩ := win 1 0 0 (by simpa using hr.le) (by simpa using hr.le) (by simpa using hr.le)
  exact ⟨r,t,hr,hr',ht,ht',B,window_constant W hC⟩

theorem rational_choices {J G Cν cν : ℝ} (hJ : 0 < J) (hG : 0 < G)
    (hC : 0 < Cν) (hcν : 0 < cν) :
    ∃ c d : ℚ, 0 < c ∧ (c : ℝ) ≤ 1 ∧ (c : ℝ) ≤ cν*J/(250*G*Cν^2) ∧
      0 < d ∧ (d : ℝ) ≤ cν^2/2 := by
  obtain ⟨c,hl,hh⟩ := exists_rat_btwn (lt_min (by norm_num : (0:ℝ)<1)
    (by positivity : 0 < cν*J/(250*G*Cν^2)))
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (by positivity : 0 < cν^2/2)
  exact ⟨c, d, by exact_mod_cast hl, hh.le.trans (min_le_left ..),
    hh.le.trans (min_le_right ..), by exact_mod_cast hd, hd'.le⟩

end MostLikelyDelaunay.PaperConstants
