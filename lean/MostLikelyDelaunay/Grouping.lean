-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.SharedCoordinates
import MostLikelyDelaunay.LocalMajorants

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Grouping

open SharedCoordinates LocalMajorants

noncomputable def remaining {ι B : Type*} [Fintype ι] (left right : B → ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∀ x, left x ≠ i ∧ right x ≠ i)

theorem slot_bijective {ι B : Type*} [Fintype ι] (left right : B → ι)
    (hd : ∀ x, left x ≠ right x)
    (hinc : ∀ i x y, (i = left x ∨ i = right x) → (i = left y ∨ i = right y) → x = y) :
    Function.Bijective (slot left right (fun j : remaining left right => (j : ι))) := by
  classical
  have hrest (j : remaining left right) (x : B) : left x ≠ j.val ∧ right x ≠ j.val := by
    have hj := j.property
    simpa [remaining] using (show ∀ y, left y ≠ j.val ∧ right y ≠ j.val from
      (Finset.mem_filter.mp hj).2) x
  have sep (x y : B) : left x ≠ right y := by
    intro he
    have hxy := hinc (left x) x y (Or.inl rfl) (Or.inr he)
    exact hd x (hxy ▸ he)
  constructor
  · intro i j hij
    rcases i with (x | x) | k <;> rcases j with (y | y) | l
    · exact congrArg (fun t => Sum.inl (Sum.inl t)) (hinc _ x y (Or.inl rfl) (Or.inl hij))
    · exact False.elim (sep x y hij)
    · exact False.elim ((hrest l x).1 hij)
    · exact False.elim (sep y x hij.symm)
    · exact congrArg (fun t => Sum.inl (Sum.inr t)) (hinc _ x y (Or.inr rfl) (Or.inr hij))
    · exact False.elim ((hrest l x).2 hij)
    · exact False.elim ((hrest k y).1 hij.symm)
    · exact False.elim ((hrest k y).2 hij.symm)
    · exact congrArg Sum.inr (Subtype.ext hij)
  · intro i
    by_cases h : ∃ x, left x = i ∨ right x = i
    · obtain ⟨x, hx | hx⟩ := h
      · exact ⟨Sum.inl (Sum.inl x), hx⟩
      · exact ⟨Sum.inl (Sum.inr x), hx⟩
    · refine ⟨Sum.inr ⟨i, ?_⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x =>
        ⟨fun e => h ⟨x, Or.inl e⟩, fun e => h ⟨x, Or.inr e⟩⟩⟩

noncomputable def factor {ι : Type*} [DecidableEq ι] (K : Finset ι) (C G t : ℝ)
    (θ : ι → ℝ) (i : ι) (r : ℝ × ℝ) : ℝ :=
  if i ∈ K then cell C G t (θ i) r else 1

theorem majorant_integral_eq_groups {ι B : Type*} [Fintype ι] [Fintype B] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (pred : ι → ι) (hp : Function.Injective pred)
    (left right : B → ι) (hd : ∀ x, left x ≠ right x)
    (hinc : ∀ i x y, (i = left x ∨ i = right x) → (i = left y ∨ i = right y) → x = y)
    (K : Finset ι) (C G t t' : ℝ) (θ : ι → ℝ) :
    (∫ z, (∏ i ∈ K, cell C G t (θ i) (pairs pred z i)) *
       (∏ x, bridge C t' (pairs pred z (left x), pairs pred z (right x))) ∂BlockLaw.sharedLaw μ) =
      (∏ x, ∫ e : TwoPairs, bridge C t' e * factor K C G t θ (left x) e.1 *
        factor K C G t θ (right x) e.2 ∂(μ.prod μ).prod (μ.prod μ)) *
      (∏ j : remaining left right, ∫ r, factor K C G t θ j.val r ∂μ.prod μ) := by
  classical
  let J := ↥(remaining left right)
  let single : J → ι := Subtype.val
  let D := factor K C G t θ
  let E := fun (x : B) (r : TwoPairs) => bridge C t' r * D (left x) r.1 * D (right x) r.2
  have hslot := slot_bijective left right hd hinc
  have hD (i : ι) : Measurable (D i) := by
    change Measurable (fun r => if i ∈ K then cell C G t (θ i) r else (1 : ℝ))
    by_cases hi : i ∈ K
    · simpa [hi] using measurable_cell C G t (θ i)
    · simp [hi]
  have hE (x : B) : Measurable (E x) :=
    ((measurable_bridge C t').mul ((hD _).comp measurable_fst)).mul ((hD _).comp measurable_snd)
  change _ = (∏ x, ∫ e, E x e ∂(μ.prod μ).prod (μ.prod μ)) *
    (∏ j : J, ∫ r, D (single j) r ∂μ.prod μ)
  rw [← grouped_integral μ pred hp left right single hslot.1 E (fun j => D (single j))
    hE (fun j => hD (single j))]
  apply integral_congr_ae
  filter_upwards with z
  let d := fun i => D i (pairs pred z i)
  have hc : (∏ i ∈ K, cell C G t (θ i) (pairs pred z i)) = ∏ i, d i := by
    simp [d, D, factor]
  let e := Equiv.ofBijective (slot left right single) hslot
  have he := e.prod_comp d
  change (∏ k : (B ⊕ B) ⊕ J, d (slot left right single k)) = ∏ i, d i at he
  simp only [Fintype.prod_sum_type] at he
  rw [hc, ← he]
  dsimp [E, d, slot]
  simp only [Finset.prod_mul_distrib]
  ring

end MostLikelyDelaunay.Grouping
