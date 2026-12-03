-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MostLikelyDelaunay.RationalGrid

theorem cubic_budget (n : ℕ) : n + n.choose 2 + 2*n.choose 3 ≤ n^3 := by
  have pairs (m : ℕ) : 2*m.choose 2 ≤ m^2 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.choose_succ_succ m 1,Nat.choose_one_right]
      nlinarith only [ih]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1,Nat.choose_one_right,Nat.choose_succ_succ n 2]
    nlinarith only [ih,pairs n,Nat.zero_le n,Nat.zero_le (n^2)]

theorem exists_avoiding {α : Type*} [DecidableEq α] (S grid : Finset α) (n k : ℕ)
    (hS : S.card ≤ n) (size : k = n^3+1) (gcard : grid.card = k*k)
    (lines circles : Finset α → Finset α)
    (hline : ∀ p ∈ S.powersetCard 2, (lines p).card ≤ k)
    (hcirc : ∀ t ∈ S.powersetCard 3, (circles t).card ≤ 2*k) :
    ∃ x ∈ grid, x ∉ S ∧ (∀ p ∈ S.powersetCard 2, x ∉ lines p) ∧
      ∀ t ∈ S.powersetCard 3, x ∉ circles t := by
  let L := (S.powersetCard 2).biUnion lines
  let C := (S.powersetCard 3).biUnion circles
  have unionCost (j h : ℕ) (sets : Finset α → Finset α)
      (cost : ∀ u ∈ S.powersetCard j, (sets u).card ≤ h) :
      ((S.powersetCard j).biUnion sets).card ≤ n.choose j * h := by
    calc
      _ ≤ ∑ u ∈ S.powersetCard j, (sets u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S.powersetCard j, h := Finset.sum_le_sum cost
      _ = S.card.choose j * h := by simp [Finset.card_powersetCard]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hS)
  have small : (S ∪ L ∪ C).card ≤ n + n.choose 2*k + n.choose 3*(2*k) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add
      ((Finset.card_union_le ..).trans (Nat.add_le_add hS (unionCost 2 k lines hline)))
      (unionCost 3 (2*k) circles hcirc))
  have kpos : 0 < k := by omega
  have step : n + n.choose 2*k + n.choose 3*(2*k) ≤ n^3*k := by
    calc
      _ ≤ n*k + n.choose 2*k + n.choose 3*(2*k) := by
        gcongr
        exact Nat.le_mul_of_pos_right _ kpos
      _ = (n + n.choose 2 + 2*n.choose 3)*k := by ring
      _ ≤ n^3*k := Nat.mul_le_mul_right _ (cubic_budget n)
  have strict : (S ∪ L ∪ C).card < grid.card := by
    rw [gcard]
    exact (small.trans step).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : n^3 < k) kpos)
  obtain ⟨x,hx,free⟩ := Finset.exists_mem_notMem_of_card_lt_card strict
  simp only [Finset.mem_union,not_or] at free
  exact ⟨x,hx,free.1.1,fun p hp hit => free.1.2 (Finset.mem_biUnion.mpr ⟨p,hp,hit⟩),
    fun t ht hit => free.2 (Finset.mem_biUnion.mpr ⟨t,ht,hit⟩)⟩

end MostLikelyDelaunay.RationalGrid
