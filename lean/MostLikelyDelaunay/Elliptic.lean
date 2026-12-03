-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.Strip
import MostLikelyDelaunay.DensityNormalization

namespace MostLikelyDelaunay.Elliptic
open MeasureTheory EllipticProjection Strip

theorem strip_bound (ν : Measure ℂ) (μ : Measure ℝ) (M : ℂ ≃L[ℝ] ℂ)
    (common : ∀ u : ℂ, ‖u‖=1 → ν.map (fun z => inner ℝ u z)=μ)
    {G : ℝ} (hG : 0≤G) (dom : μ ≤ ENNReal.ofReal G • volume) :
    BoundedStrips (ν.map M) (G*‖(M.symm : ℂ →L[ℝ] ℂ)‖) := by
  intro u hu a b ab
  let f := fun z : ℂ => inner ℝ u z
  let s := scale (M : ℂ →L[ℝ] ℂ) u
  let k := ‖(M.symm : ℂ →L[ℝ] ℂ)‖
  obtain ⟨hp,hl,_⟩ := scale_bounds M hu
  change 0<s at hp
  change k⁻¹≤s at hl
  have hk : 0<k := by
    by_contra! h
    have z : (M.symm : ℂ →L[ℝ] ℂ)=0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have bad := DFunLike.congr_fun z (M 1)
    change M.symm (M 1)=0 at bad
    simp at bad
  have inv : s⁻¹≤k := by
    rw [inv_le_comm₀ hp hk]
    exact hl
  have hm : Measurable f := (continuous_const.inner continuous_id).measurable
  have law := image_unit_law ν μ common M hu
  have pre : (fun x : ℝ => s*x) ⁻¹' Set.Icc a b = Set.Icc (a/s) (b/s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Icc,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm s x]
  have key : (ν.map M) (f ⁻¹' Set.Icc a b)=μ (Set.Icc (a/s) (b/s)) := by
    rw [←Measure.map_apply hm measurableSet_Icc]
    change ((ν.map M).map (fun z=>inner ℝ u z)) _ = _
    rw [law,Measure.map_apply (show Measurable (fun x : ℝ=>s*x) by fun_prop) measurableSet_Icc]
    exact congrArg μ pre
  have measureBound := dom (Set.Icc (a/s) (b/s))
  rw [Measure.smul_apply,smul_eq_mul,Real.volume_Icc,←ENNReal.ofReal_mul hG] at measureBound
  rw [measureReal_def,key]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top measureBound).trans
  rw [ENNReal.toReal_ofReal (mul_nonneg hG (sub_nonneg.mpr ((div_le_div_iff_of_pos_right hp).2 ab)))]
  change G*(b/s-a/s)≤G*k*(b-a)
  calc
    _ = (G*(b-a))*s⁻¹ := by rw [←sub_div,div_eq_mul_inv];ring
    _ ≤ (G*(b-a))*k := mul_le_mul_of_nonneg_left inv (mul_nonneg hG (sub_nonneg.mpr ab))
    _ = _ := by ring

theorem circle (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) (M : ℂ ≃L[ℝ] ℂ)
    (common : ∀ u : ℂ, ‖u‖=1 → ν.map (fun z=>inner ℝ u z)=μ)
    {G : ℝ} (hG : 0≤G) (dom : μ ≤ ENNReal.ofReal G • volume) (o : ℂ) (R : ℝ) :
    (ν.map M) {z | ‖z-o‖=R}=0 := by
  let : IsProbabilityMeasure (ν.map M) := (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).2 inferInstance
  exact circle_zero _ (mul_nonneg hG (norm_nonneg _)) (strip_bound ν μ M common hG dom) o R

end MostLikelyDelaunay.Elliptic
