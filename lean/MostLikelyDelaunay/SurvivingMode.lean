-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.PartialReadout

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.SurvivingMode

theorem one_site {ι X C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X) (hL : MeasurableSet L)
    (f : (ι → X) → C → Bool) (hf : Measurable f) (s : C → Bool) (i : ι)
    (U : Finset C) (hu : U.card ≤ 2)
    (intact : ∀ x y : ι → X, (∀ j, j ≠ i → x j = y j) → ∀ c, c ∉ U → f x c = f y c)
    {P : ℝ} (cap : ∀ t, (Measure.pi (fun _ : ι => μ)).real (f ⁻¹' {t}) ≤ P) :
    (Measure.pi (fun _ : ι => μ)).real {x | f x = s ∧ x i ∈ L} ≤ 4*μ.real L*P := by
  classical
  let ρ := Measure.pi (fun _ : ι => μ)
  let A := f ⁻¹' {t | PartialReadout.agreesOff U s t}
  have hA : MeasurableSet A := hf (Set.toFinite _).measurableSet
  have localA (x y : ι → X) (hx : ∀ j, j ∉ ({i}: Finset ι) → x j = y j) :
      x ∈ A ↔ y ∈ A := by
    have h := intact x y (fun j hj => hx j (by simpa only [Finset.mem_singleton] using hj))
    constructor <;> intro ha c hc
    · exact (h c hc).symm.trans (ha c hc)
    · exact (h c hc).trans (ha c hc)
  have sub : {x : ι → X | f x = s ∧ x i ∈ L} ⊆ {x | ∀ j ∈ ({i} : Finset ι), x j ∈ L} ∩ A := by
    intro x hx
    exact ⟨fun j hj => (Finset.mem_singleton.mp hj) ▸ hx.2, fun c _ => congrFun hx.1 c⟩
  have bd : ρ.real A ≤ 2^U.card * P := PartialReadout.event_bound ρ f hf U s cap
  have n : (2:ℝ)^U.card ≤ 4 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hu).trans_eq (by norm_num)
  have hp : 0 ≤ P := measureReal_nonneg.trans (cap s)
  have eq := PartialReadout.mask_probability μ x₀ ({i}: Finset ι) L hL A hA localA
  simp only [Finset.card_singleton,pow_one] at eq
  calc
    _ ≤ _ := measureReal_mono sub
    _ = _ := eq
    _ ≤ _ := mul_le_mul_of_nonneg_left (bd.trans (mul_le_mul_of_nonneg_right n hp)) measureReal_nonneg
    _ = _ := by ring

theorem lower {ι X C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X) (hL : MeasurableSet L)
    (f : (ι → X) → C → Bool) (hf : Measurable f) (s : C → Bool)
    (U : ι → Finset C) (hu : ∀ i, (U i).card ≤ 2)
    (intact : ∀ i (x y : ι → X), (∀ j, j ≠ i → x j = y j) → ∀ c, c ∉ U i → f x c = f y c)
    (T N : Set (ι → X))
    (stable : ∀ x, f x = s → x ∉ N → (∀ i, x i ∉ L) → x ∈ T)
    {P : ℝ} (modal : (Measure.pi (fun _ : ι => μ)).real (f ⁻¹' {s}) = P)
    (cap : ∀ t, (Measure.pi (fun _ : ι => μ)).real (f ⁻¹' {t}) ≤ P) :
    let ρ := Measure.pi (fun _ : ι => μ)
    (1-4*Fintype.card ι*μ.real L)*P - ρ.real N ≤ ρ.real T := by
  classical
  intro ρ
  let both (i : ι) := {x | f x = s ∧ x i ∈ L}
  have sub : f ⁻¹' {s} ⊆ (T ∪ N) ∪ (⋃ i, both i) := by
    intro x hx
    by_cases hn : x ∈ N
    · exact Or.inl (Or.inr hn)
    · by_cases hl : ∀ i, x i ∉ L
      · exact Or.inl (Or.inl (stable x hx hn hl))
      · push Not at hl
        obtain ⟨i,hi⟩ := hl
        exact Or.inr (Set.mem_iUnion.mpr ⟨i,hx,hi⟩)
  have sum := (measureReal_iUnion_fintype_le (μ := ρ) both).trans (Finset.sum_le_sum
    (fun i _ => one_site μ x₀ L hL f hf s i (U i) (hu i) (intact i) cap))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  have h := (measureReal_mono (μ := ρ) sub).trans (measureReal_union_le _ _)
  have tn := measureReal_union_le (μ := ρ) T N
  change ρ.real (f ⁻¹' {s}) = P at modal
  linarith only [sum,h,tn,modal]

end MostLikelyDelaunay.SurvivingMode
