-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RadialProjectionPolar
import MostLikelyDelaunay.RadialProjectionSharpIntegral
import MostLikelyDelaunay.RadialProjectionScalar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace MostLikelyDelaunay.RadialProjection

theorem sharp_density_bound {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ r,0≤φ r)
    {M : ℝ} (hb : ∀ r,φ r≤M) [IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r)))] (x : ℝ) :
    (density (fun r => ENNReal.ofReal (φ r)) x).toReal ≤ 2*√(M/Real.pi) := by
  let ρ := fun r => ENNReal.ofReal (φ r)
  have mr : Measurable ρ := hm.ennreal_ofReal
  let f := fun y => φ (radius x y)
  have mf : Measurable f := hm.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).measurable
  have fn (y : ℝ) : 0≤f y := hp _
  have J : weighted ρ < ∞ := weighted_finite hm hp
  have polar := congrArg ENNReal.toReal (polar_normalization (ρ:=ρ) mr)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_one] at polar
  have top : density ρ x < ∞ := (slice_bound ρ mr (fun r => ENNReal.ofReal_le_ofReal (hb r)) x).trans_lt
    (by have := J.ne; finiteness)
  have fi : Integrable f :=
    ⟨mf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all volume fn)).2 top⟩
  have hy : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤y*f y :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun y h => mul_nonneg (le_of_lt h) (fn y))
  have w := weighted_slice ρ x
  have ww : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y*f y)) ≤ weighted ρ := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) w
    exact (ae_restrict_mem measurableSet_Ioi).mono fun y h => ENNReal.ofReal_mul (le_of_lt h)
  have yi : IntegrableOn (fun y => y*f y) (Ioi 0) :=
    ⟨(measurable_id.mul mf).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hy).2 (ww.trans_lt J)⟩
  have weight : (∫ y in Ioi (0:ℝ), y*f y) ≤ (weighted ρ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hy yi.1]
    exact ENNReal.toReal_mono J.ne ww
  by_cases hM : 0<M
  · let a := 1/√(M*Real.pi)
    have sa : 0<√(M*Real.pi) := Real.sqrt_pos.2 (mul_pos hM Real.pi_pos)
    have ap : 0<a := by dsimp [a]; positivity
    have haux := tent_bound ap fn (fun y => hb (radius x y)) fi.integrableOn yi
    have hval : (density ρ x).toReal = ∫ y, f y := (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fn) fi.1).symm
    have bothRays : (∫ y, f y) = 2*(∫ y in Ioi (0:ℝ), f y) := by
      simpa only [f,radius,sq_abs] using (integral_comp_abs (f:=f))
    have sqroot := Real.sq_sqrt (mul_nonneg hM.le Real.pi_pos.le)
    have av : M*a^2 = 1/Real.pi := by
      dsimp [a]; rw [div_pow,sqroot]; field_simp
    have jv : (weighted ρ).toReal = 1/(2*Real.pi) := (eq_div_iff (by positivity : 2*Real.pi≠0)).2 polar
    have scaled : a*(∫ y in Ioi (0:ℝ), f y) ≤ 1/Real.pi := by
      rw [av] at haux; rw [jv] at weight
      nlinarith only [haux,weight,show 1/(2*Real.pi)=(1/Real.pi)/2 by ring]
    have eq : (1/Real.pi)/a=√(M/Real.pi) := by
      dsimp [a]; rw [Real.sqrt_div hM.le,Real.sqrt_mul hM.le]
      have eqπ := Real.sq_sqrt Real.pi_pos.le
      have sπ := Real.sqrt_pos.2 Real.pi_pos
      field_simp; nlinarith only [eqπ]
    have upper := (le_div_iff₀ ap).2 (by linarith only [scaled] : (∫ y in Ioi (0:ℝ), f y)*a≤1/Real.pi)
    change (density ρ x).toReal≤_
    rw [hval,bothRays,←eq]; linarith only [upper]
  · have zero (r : ℝ) : φ r=0 := by linarith only [hp r,hb r,le_of_not_gt hM]
    simp [zero,density]

theorem sharp_domination {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ r,0≤φ r)
    {M : ℝ} (hb : ∀ r,φ r≤M) [IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r)))]
    (u : ℂ) (hu : ‖u‖=1) :
    (law (fun r => ENNReal.ofReal (φ r))).map (fun z => inner ℝ u z)
      ≤ ENNReal.ofReal (2*√(M/Real.pi)) • volume := by
  let ρ := fun r => ENNReal.ofReal (φ r)
  have mr : Measurable ρ := hm.ennreal_ofReal
  obtain ⟨_,_,_,_,all⟩ := unit_projections hm hp hb
  rw [(all u hu).map_eq,real_part_law mr,← withDensity_const]
  apply withDensity_mono
  apply ae_of_all
  intro x
  have J := weighted_finite hm hp
  have top : density ρ x≠∞ := ((slice_bound ρ mr (fun r => ENNReal.ofReal_le_ofReal (hb r)) x).trans_lt
    (by have := J.ne; finiteness)).ne
  have h := ENNReal.ofReal_le_ofReal (sharp_density_bound hm hp hb x)
  change ENNReal.ofReal (density ρ x).toReal ≤ _ at h
  rwa [ENNReal.ofReal_toReal top] at h

end MostLikelyDelaunay.RadialProjection
