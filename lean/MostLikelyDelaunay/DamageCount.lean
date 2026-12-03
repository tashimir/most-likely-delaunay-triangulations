-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.LatticePacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MostLikelyDelaunay.DamageCount

open LatticePacking
open scoped BigOperators

private theorem small_image {C B : Type*} [DecidableEq B] (s : Finset C) (block : C → B)
    (same : ∀ c ∈ s, ∀ d ∈ s, block c = block d) : (s.image block).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
  exact same c hc d hd

private theorem union_bound {I C : Type*} [DecidableEq C] (large : Finset I)
    (hit : I → Finset C) (U : Finset C) {k : ℕ} (per_site : ∀ i ∈ large, (hit i).card ≤ k)
    (cover : ∀ c ∈ U, ∃ i ∈ large, c ∈ hit i) : U.card ≤ k*large.card := by
  calc
    U.card ≤ (large.biUnion hit).card := Finset.card_le_card fun c hc =>
      Finset.mem_biUnion.mpr (cover c hc)
    _ ≤ ∑ i ∈ large, (hit i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ large, k := Finset.sum_le_sum per_site
    _ = k*large.card := by simp [Nat.mul_comm]

theorem bounds {I C B : Type*} [DecidableEq B] (large : Finset I) (unread : Finset C)
    (loc : C → Grid) (hinj : Function.Injective loc) (block : C → B)
    (separated : ∀ c d, block c ≠ block d → 16 ≤ sqdist (centre (loc c)) (centre (loc d)))
    (source : I → Finset C) (position : I → Point)
    (source_cells : ∀ i ∈ large, (source i).card ≤ 2)
    (source_block : ∀ i ∈ large, ∀ c ∈ source i, ∀ d ∈ source i, block c = block d)
    (covers : ∀ c ∈ unread, ∃ i ∈ large, c ∈ source i ∨ reaches (position i) (loc c)) :
    unread.card ≤ 4*large.card ∧ (unread.image block).card ≤ 2*large.card := by
  classical
  let reached (i : I) := unread.filter fun c => reaches (position i) (loc c)
  let hit (i : I) := source i ∪ reached i
  have target_cells (i : I) : (reached i).card ≤ 2 :=
    at_most_two loc hinj (position i) (reached i) fun _ hc => (Finset.mem_filter.mp hc).2
  have target_block (i : I) : ((reached i).image block).card ≤ 1 := by
    apply small_image
    intro c hc d hd
    by_contra hne
    have near := pair_distance (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2
    linarith only [near, separated c d hne]
  have cover : ∀ c ∈ unread, ∃ i ∈ large, c ∈ hit i := by
    intro c hc
    obtain ⟨i,hi,hc'⟩ := covers c hc
    exact ⟨i,hi, Finset.mem_union.mpr (hc'.imp_right fun h => Finset.mem_filter.mpr ⟨hc,h⟩)⟩
  constructor
  · apply union_bound large hit unread _ cover
    intro i hi
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (source_cells i hi) (target_cells i))
  · apply union_bound large (fun i => (hit i).image block) (unread.image block)
    · intro i hi
      change ((source i ∪ reached i).image block).card ≤ 2
      rw [Finset.image_union]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add
        (small_image (source i) block (source_block i hi)) (target_block i))
    · intro b hb
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i,hi,hh⟩ := cover c hc
      exact ⟨i, hi, Finset.mem_image_of_mem _ hh⟩

theorem by_block {C B : Type*} [DecidableEq B] [Fintype B] (U : Finset C)
    (block : C → B) :
    (∑ b : B, (U.filter fun c => block c = b).card) = U.card ∧
    (Finset.univ.filter fun b => 0 < (U.filter fun c => block c = b).card).card =
       (U.image block).card := by
  classical
  constructor
  · simpa using
      Finset.sum_card_fiberwise_eq_card_filter U (Finset.univ : Finset B) block
  · congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_pos, Finset.Nonempty,
      Finset.mem_image]

end MostLikelyDelaunay.DamageCount
