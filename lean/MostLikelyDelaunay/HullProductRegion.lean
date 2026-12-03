-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCalibration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

namespace MostLikelyDelaunay.HullProductRegion

open MeasureTheory Set HullCalibration

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]

private noncomputable def test (E : Set X) : X → ℝ := E.indicator 1

private theorem expectation (μ : Measure X) (E : Set X) (h : MeasurableSet E) :
    (∫ z, test E z ∂μ) = μ.real E := integral_indicator_one h

private def chosen (S : Finset I) (E : I → Set X) (i : I) : Set X :=
  if i∈S then E i else (E i)ᶜ

omit [Fintype I] in
private theorem chosen_meas (S : Finset I) (E : I → Set X) (hE : ∀ i, MeasurableSet (E i)) (i : I) :
    MeasurableSet (chosen S E i) := by by_cases h : i∈S <;> simp [chosen,h,hE]

noncomputable def mask (S : Finset I) (E : I → Set X) (z : I → X) : ℝ :=
  ∏ i, test (chosen S E i) (z i)

private theorem expected_mask (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset I) (E : I → Set X) (meas : ∀ i, MeasurableSet (E i)) :
    (∫ z, mask S E z ∂Measure.pi μ) = pattern S (fun i => (μ i).real (E i)) := by
  unfold mask pattern
  rw [integral_fintype_prod_eq_prod]; apply Finset.prod_congr rfl
  intro i _; rw [expectation _ _ (chosen_meas S E meas i),factor]
  by_cases h : i∈S
  · simp [h,chosen]
  · simp [h,chosen,measureReal_compl (meas i)]

private noncomputable def term (S : Finset I) (E : I → Set X) (v : I → X → ℝ) (i j : I) (z : X) :=
  test (chosen S E j) z * if j=i then v i z else 1

omit [MeasurableSpace X] in
private theorem mul_mask (S : Finset I) (E : I → Set X) (v : I → X → ℝ) (i : I) (z : I → X) :
    mask S E z * v i (z i) = ∏ j, term S E v i j (z j) := by
  unfold term mask
  rw [Finset.prod_mul_distrib]; congr 1; simp

theorem opening_score (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (E : I → Set X) (meas : ∀ i, MeasurableSet (E i)) (v : I → X → ℝ)
    (hInt : ∀ i, Integrable (v i) (μ i)) (positive : ∀ i, 0<(μ i).real (E i))
    (B : ℝ) (S : Finset I) :
    (∫ z, mask S E z*(B+∑ i∈S, v i (z i)) ∂Measure.pi μ) =
      pattern S (fun i => (μ i).real (E i)) *
        (B+∑ i∈S, (∫ z in E i, v i z ∂(μ i))/(μ i).real (E i)) := by
  classical
  let w := fun i => (∫ z in E i, v i z ∂(μ i))/(μ i).real (E i)
  let p := fun i => (μ i).real (E i)
  have intT (j : I) : Integrable (test (chosen S E j)) (μ j) :=
    (integrable_const 1).indicator (chosen_meas S E meas j)
  have intF (i j : I) : Integrable (term S E v i j) (μ j) := by
    by_cases eq : j=i
    · subst j; apply ((hInt i).indicator (chosen_meas S E meas i)).congr
      filter_upwards with z; by_cases hz : z ∈ chosen S E i
      · simp [test,term,hz]
      · simp [test,term,hz]
    · have same : term S E v i j = test (chosen S E j) := by funext z; simp [term,eq]
      rw [same]; exact intT j
  have hmask : Integrable (mask S E) (Measure.pi μ) := Integrable.fintype_prod intT
  have intOne (i : I) : Integrable (fun z => mask S E z*v i (z i)) (Measure.pi μ) := by
    simp_rw [mul_mask S E v i]; exact Integrable.fintype_prod (intF i)
  have one (i : I) (h : i∈S) :
      (∫ z,mask S E z*v i (z i) ∂Measure.pi μ) = pattern S p*w i := by
    simp_rw [mul_mask S E v i]; rw [integral_fintype_prod_eq_prod,pattern]
    rw [←Finset.univ.mul_prod_erase (fun j => ∫ z, term S E v i j z ∂μ j) (Finset.mem_univ i),
        ←Finset.univ.mul_prod_erase (fun j => factor S p j) (Finset.mem_univ i)]
    have diag : (∫ z, term S E v i i z ∂μ i) = ∫ z in E i,v i z ∂μ i := by
      rw [← integral_indicator (meas i)]
      apply integral_congr_ae; filter_upwards with z
      by_cases hz : z ∈ E i <;> simp [term,test,chosen,h,hz]
    have rest : (∏ j∈Finset.univ.erase i,∫ z,term S E v i j z ∂μ j) =
        ∏ j∈Finset.univ.erase i, factor S p j := by
      apply Finset.prod_congr rfl; intro j hj
      have ne := (Finset.mem_erase.mp hj).1
      simp only [term,ne,ite_false,mul_one,expectation _ _ (chosen_meas S E meas j)]
      by_cases hj : j∈S
      · simp [chosen,factor,hj,p]
      · simp [chosen,factor,hj,p,measureReal_compl (meas j)]
    rw [diag,rest]; simp only [factor,h,ite_true,w,p]
    field_simp [(positive i).ne']
  simp_rw [mul_add, Finset.mul_sum]
  rw [integral_add (hmask.mul_const B) (integrable_finsetSum S (fun i _ => intOne i)),
      integral_mul_const,expected_mask μ S E meas,integral_finsetSum S (fun i _ => intOne i)]
  change pattern S p*B+_ = pattern S p*B+_
  exact congrArg (_+·) (Finset.sum_congr rfl one)

private theorem section_integral {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (H : Set (Z × Y)) (hm : MeasurableSet H) :
    (μ.prod ν).real H = ∫ z, ν.real (Prod.mk z ⁻¹' H) ∂μ := by
  have hi : Integrable (H.indicator (1 : Z × Y → ℝ)) (μ.prod ν) :=
    (integrable_const 1).indicator hm
  rw [←integral_indicator_one hm,integral_prod _ hi]
  apply integral_congr_ae; filter_upwards with z
  rw [←integral_indicator_one (measurable_prodMk_left hm : MeasurableSet (Prod.mk z ⁻¹' H))]
  rfl

private theorem fibre_int {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (E : Set (Z × Y)) (meas : MeasurableSet E) :
    Integrable (fun z => ν.real (Prod.mk z ⁻¹' E)) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((measurable_measure_prodMk_left meas).ennreal_toReal).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    simp

theorem joint_region_error (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure Y) [IsProbabilityMeasure ν] (E : I → Set X) (meas : ∀ i, MeasurableSet (E i))
    (caps : I → Set (X × Y)) (hm : ∀ i, MeasurableSet (caps i)) (positive : ∀ i, 0<(μ i).real (E i))
    (core : Set Y) (S : Finset I) (H : Set ((I → X) × Y)) (hH : MeasurableSet H)
    (bad : Set (I→X)) (hbad : MeasurableSet bad)
    (sections : ∀ z ∉ bad, ν.real (Prod.mk z ⁻¹' H) =
      mask S E z*(ν.real core+∑ i∈S,ν.real (Prod.mk (z i) ⁻¹' caps i))) :
    |((Measure.pi μ).prod ν).real H -
      pattern S (fun i => (μ i).real (E i)) *
        (ν.real core+∑ i∈S,(∫ x in E i,ν.real (Prod.mk x ⁻¹' caps i) ∂μ i)/(μ i).real (E i))|
        ≤ (S.card+2:ℝ)*(Measure.pi μ).real bad := by
  let v := fun (i:I) (z:X) => ν.real (Prod.mk z ⁻¹' caps i)
  let f := fun (z:I → X) => ν.real (Prod.mk z ⁻¹' H)
  let g := fun (z:I → X) => mask S E z*(ν.real core+∑ i∈S,v i (z i))
  let C : ℝ := S.card+2
  let P := Measure.pi μ
  have iF : Integrable f P := fibre_int _ _ _ hH
  have measurableMask : Measurable (mask S E) := by
    apply Finset.measurable_prod; intro i _; apply Measurable.comp _ (measurable_pi_apply i)
    exact measurable_const.indicator (chosen_meas S E meas i)
  have one_fibre (A : Set Y) : ν.real A≤1 := by simp
  have bounds (z:I→X) : 0≤g z ∧ g z≤1+S.card := by
    have one (j:I) : test (chosen S E j) (z j) ∈ Icc 0 1 := by
      by_cases h : z j ∈ chosen S E j <;> simp [test,h]
    have bm : mask S E z ∈ Icc 0 1 := ⟨Finset.prod_nonneg (fun j _ => (one j).1),
      Finset.prod_le_one₀ (fun j _ => (one j).1) (fun j _ => (one j).2)⟩
    have sum : (∑ i∈S,v i (z i)) ≤ S.card := by
      simpa using (Finset.sum_le_sum (s:=S) (g:=fun _=> (1:ℝ)) (fun i _=> one_fibre (Prod.mk (z i) ⁻¹' caps i)))
    have nn : 0≤ν.real core+∑ i∈S,v i (z i) := add_nonneg measureReal_nonneg (Finset.sum_nonneg (fun _ _=> measureReal_nonneg))
    exact ⟨mul_nonneg bm.1 nn, (mul_le_mul_of_nonneg_right bm.2 nn).trans (by
      rw [one_mul]; linarith [one_fibre core])⟩
  have iG : Integrable g P := by
    apply (integrable_const (1+(S.card:ℝ))).mono'
    · apply Measurable.aestronglyMeasurable; apply measurableMask.mul; apply measurable_const.add
      apply Finset.measurable_sum; intro i _
      exact ((measurable_measure_prodMk_left (hm i)).ennreal_toReal).comp (measurable_pi_apply i)
    · filter_upwards with z; rw [Real.norm_eq_abs,abs_of_nonneg (bounds z).1]; exact (bounds z).2
  have onBad : ∀ z, |f z-g z| ≤ bad.indicator (fun _=>C) z := by
    intro z
    by_cases h : z ∈ bad
    · rw [indicator_of_mem h,abs_le]
      have h0 : 0≤f z := measureReal_nonneg
      have h1 : f z≤1 := one_fibre (Prod.mk z ⁻¹' H)
      dsimp [C]; constructor <;> linarith [(bounds z).1,(bounds z).2, Nat.cast_nonneg (α:=ℝ) S.card]
    · rw [indicator_of_notMem h,show f z=g z from sections z h,sub_self,abs_zero]
  rw [section_integral _ _ _ hH, ←opening_score μ E meas v (fun i=>fibre_int _ _ _ (hm i)) positive (ν.real core) S]
  change |(∫ z,f z ∂P) - ∫ z,g z ∂P| ≤ _
  rw [←integral_sub iF iG]
  calc
    _ ≤ ∫ z, |f z-g z| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ z, bad.indicator (fun _=>C) z ∂P :=
      integral_mono (iF.sub iG).abs ((integrable_const C).indicator hbad) onBad
    _ = _ := by rw [integral_indicator_const _ hbad]; simp [P,C,smul_eq_mul,mul_comm]

end MostLikelyDelaunay.HullProductRegion
