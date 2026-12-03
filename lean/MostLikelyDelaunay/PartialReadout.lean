-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SharedCoordinates
import MostLikelyDelaunay.FieldGrid

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.PartialReadout

def agreesOff {C : Type*} (U : Finset C) (s t : C → Bool) : Prop :=
  ∀ i, i ∉ U → t i = s i

theorem event_bound {C Ω : Type*} [Fintype C] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → C → Bool)
    (hf : Measurable f) (U : Finset C) (s : C → Bool) {P : ℝ}
    (cap : ∀ t, μ.real (f ⁻¹' {t}) ≤ P) :
    μ.real {x | agreesOff U s (f x)} ≤ (2:ℝ)^U.card * P := by
  classical
  let B := Finset.univ.filter (agreesOff U s)
  have mem (t : C → Bool) : t ∈ B ↔ agreesOff U s t := by simp [B]
  let restrict (t : ↥B) : ↥U → Bool := fun i => t.val i
  have hinj : Function.Injective restrict := by
    intro t v eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ U
    · exact congrFun eq ⟨i,hi⟩
    · exact ((mem _).mp t.property i hi).trans ((mem _).mp v.property i hi).symm
  have card : B.card ≤ 2^U.card := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] using Fintype.card_le_of_injective restrict hinj
  have seteq : {x | agreesOff U s (f x)} = f ⁻¹' (B : Set (C → Bool)) := by
    ext x
    exact (mem (f x)).symm
  rw [seteq, ← sum_measureReal_preimage_singleton B (fun t _ => hf (measurableSet_singleton t))]
  have hP : 0 ≤ P := measureReal_nonneg.trans (cap s)
  calc
    _ ≤ ∑ _ ∈ B, P := Finset.sum_le_sum fun t _ => cap t
    _ = B.card * P := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) hP

theorem no_holes {C : Type*} {U : Finset C} (h : U.card = 0) (s t : C → Bool) :
    agreesOff U s t ↔ t = s := by
  rw [Finset.card_eq_zero.mp h]
  exact ⟨fun H => funext (fun i => H i (Finset.notMem_empty i)),fun he _ _ => congrFun he _⟩

theorem mask_probability {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X)
    (I : Finset ι) (L : Set X) (hL : MeasurableSet L)
    (A : Set (ι → X)) (hA : MeasurableSet A)
    (locality : ∀ x y : ι → X, (∀ i, i ∉ I → x i = y i) → (x ∈ A ↔ y ∈ A)) :
    (Measure.pi (fun _ : ι => μ)).real ({x | ∀ i ∈ I, x i ∈ L} ∩ A) =
      (μ.real L)^I.card * (Measure.pi (fun _ : ι => μ)).real A := by
  classical
  let ρ := Measure.pi (fun _ : ι => μ)
  let get (J : Finset ι) (x : ι → X) (i : J) := x i
  let fill (y : ↥(Iᶜ) → X) (i : ι) := if hi : i ∈ Iᶜ then y ⟨i,hi⟩ else x₀
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ Iᶜ
    · simpa only [fill,dite_eq_left_of_eq_true (eq_true hi)] using (measurable_pi_apply (⟨i,hi⟩ : ↥(Iᶜ)) : Measurable (fun y : ↥(Iᶜ) → X => y ⟨i,hi⟩))
    · simp only [fill,dite_eq_right_of_eq_false (eq_false hi)]; exact measurable_const
  have Aeq : get Iᶜ ⁻¹' (fill ⁻¹' A) = A := by
    ext x
    apply locality
    intro i hi
    simp [fill,get,hi]
  let rect := Set.univ.pi (fun _ : ↥I => L)
  have req : get I ⁻¹' rect = {x | ∀ i ∈ I, x i ∈ L} := by
    ext x
    simp [rect,get]
  have ind := iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ (y : X) => y) (fun _ => aemeasurable_id)
  have pair := ind.indepFun_finset I Iᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  have eq := pair.measure_inter_preimage_eq_mul rect (fill ⁻¹' A) (MeasurableSet.univ_pi fun _ => hL) (hm hA)
  change ρ (get I ⁻¹' rect ∩ get Iᶜ ⁻¹' (fill ⁻¹' A)) = ρ (get I ⁻¹' rect) * ρ (get Iᶜ ⁻¹' (fill ⁻¹' A)) at eq
  have map := SharedCoordinates.reindex_iid μ (fun i : ↥I => i.val) Subtype.val_injective
  have prob : ρ (get I ⁻¹' rect) = (μ L)^I.card := by
    have hh := map.measure_preimage (s := rect) (MeasurableSet.univ_pi fun _ => hL).nullMeasurableSet
    change ρ (get I ⁻¹' rect) = _ at hh
    rw [hh]
    simp [rect,Measure.pi_pi]
  change (ρ _).toReal = _ * (ρ A).toReal
  rw [Aeq,prob,req] at eq
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,measureReal_def] using congrArg ENNReal.toReal eq

end MostLikelyDelaunay.PartialReadout
