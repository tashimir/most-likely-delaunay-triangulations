-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.RadialProjection

noncomputable def radius (x y : ℝ) := Real.sqrt (x^2+y^2)

noncomputable def weighted (ρ : ℝ → ℝ≥0∞) :=
  ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * ρ r

private theorem ray (ρ : ℝ → ℝ≥0∞) (x : ℝ) :
    (∫⁻ y in Ioi (1:ℝ), ρ (radius x y)) ≤ weighted ρ := by
  let f := radius x
  have pos (y : ℝ) (hy : y ∈ Ioi (1:ℝ)) : 0 < f y := by
    apply Real.sqrt_pos.2; have ht : 1<y := hy; nlinarith [sq_nonneg x,sq_nonneg (y-1)]
  have diff (y : ℝ) (hy : y ∈ Ioi (1:ℝ)) : HasDerivWithinAt f (y/(f y)) (Ioi 1) y := by
    have u : HasDerivAt (fun z : ℝ => x^2+z^2) (0+2*y) y := by
      have d : HasDerivAt (fun z : ℝ => z^2) (2*y) y := by simpa using hasDerivAt_pow 2 y
      exact (hasDerivAt_const y (x^2)).add d
    have h0 : x^2+y^2≠0 := by have h := pos y hy; dsimp [f,radius] at h; exact (Real.sqrt_pos.1 h).ne'
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt (fun z : ℝ => √(x^2+z^2)) (y/√(x^2+y^2)) y
    convert u.sqrt h0 using 1
    ring
  have mono : MonotoneOn f (Ioi 1) := by
    intro y hy z _ yz; apply Real.sqrt_le_sqrt
    have hy' : 1<y := hy
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤y+z by linarith)]
  have m := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi diff mono
    (fun r => ENNReal.ofReal r * ρ r)
  refine le_trans ?_ (le_trans m.symm.le (lintegral_mono_set (fun r ⟨y,hy,eq⟩ => eq ▸ pos y hy)))
  apply lintegral_mono_ae
  apply (ae_restrict_mem measurableSet_Ioi).mono
  intro y hy
  have hfy := pos y hy
  have hy' : (1:ℝ)≤y := le_of_lt hy
  rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg (by linarith) hfy.le),div_mul_cancel₀ _ hfy.ne']
  exact le_mul_of_one_le_left' (by simpa using (ENNReal.ofReal_le_ofReal hy'))

theorem slice_bound (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) {M : ℝ≥0∞}
    (bound : ∀ r, ρ r≤M) (x : ℝ) :
    (∫⁻ y, ρ (radius x y)) ≤ 2*M+2*weighted ρ := by
  let f := fun y => ρ (radius x y)
  have hf : Measurable f := hm.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).measurable
  let A : Set ℝ := Icc (-1) 1
  let B : Set ℝ := Ioi 1
  let C : Set ℝ := Iio (-1)
  have covered : A ∪ (B ∪ C) = univ := by ext y; simp [A,B,C]; grind
  have mid : (∫⁻ y in A, f y)≤2*M := by
    have z := lintegral_mono (μ:=volume.restrict A) (fun y => bound (radius x y))
    change (∫⁻ y in A, ρ (radius x y)) ≤ _
    convert z using 1
    norm_num [A,Real.volume_Icc,mul_comm]
  have opposite : (∫⁻ y in C, f y) = ∫⁻ y in B, f y := by
    have h := ((LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving).setLIntegral_comp_preimage
      (s:=B) measurableSet_Ioi hf
    have eq : (fun y : ℝ => -y) ⁻¹' B = C := by ext y; change 1 < -y ↔ y < -1; constructor <;> intro h <;> linarith
    change (∫⁻ y in (fun y : ℝ => -y) ⁻¹' B, f (-y)) = _ at h
    rw [eq] at h
    simpa only [f,radius,neg_sq] using h
  have sides := (lintegral_union_le (μ:=volume) f B C).trans (add_le_add (ray ρ x) (opposite.trans_le (ray ρ x)))
  calc
    _ = ∫⁻ y in A ∪ (B∪C), f y := by rw [covered,Measure.restrict_univ]
    _ ≤ _ := (lintegral_union_le f A (B∪C)).trans ((add_le_add mid sides).trans_eq (by rw [two_mul (weighted ρ)]))

end MostLikelyDelaunay.RadialProjection
