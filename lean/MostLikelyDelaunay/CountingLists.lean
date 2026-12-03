-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.CountingLocal
import Mathlib.Data.Nat.Choose.Bounds

namespace MostLikelyDelaunay.CountingLists

def limited {α : Type*} [DecidableEq α] (U : Finset α) (d : ℕ) :=
  (Finset.range (d+1)).biUnion fun s => U.powersetCard s

theorem mem_limited {α : Type*} [DecidableEq α] {A U : Finset α} {d : ℕ} :
    A∈limited U d ↔ A⊆U ∧ A.card≤d := by
  simp only [limited,Finset.mem_biUnion,Finset.mem_range,Finset.mem_powersetCard]
  constructor
  · rintro ⟨s,h,h',rfl⟩
    exact ⟨h',by omega⟩
  · rintro ⟨h,h'⟩
    exact ⟨A.card,by omega,h,rfl⟩

theorem card_limited {α : Type*} [DecidableEq α] (U : Finset α) (d : ℕ) :
    (limited U d).card ≤ (U.card+1)^d := by
  have geom (a s : ℕ) : (∑ j∈Finset.range (s+1),a^j)≤(a+1)^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ,pow_succ (a+1),pow_succ a]
      have h := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_succ a) s)
      nlinarith only [ih, h]
  apply Finset.card_biUnion_le.trans
  simp only [Finset.card_powersetCard]
  exact (Finset.sum_le_sum (fun i _ => Nat.choose_le_pow _ i)).trans (geom _ _)

theorem boundary_budget {k b n : ℕ} (hk : 1≤k) (hs : k^2≤4*n) (hb : b≤24*k) :
    (b^3+1)^(2*b) ≤ 2^(3456*n) := by
  have base : b+1≤2^(6*k) := calc
    _ ≤ 32*k := by omega
    _ ≤ 2^5*2^k := Nat.mul_le_mul_left 32 (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k)))
    _ = 2^(5+k) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have base3 : b^3+1≤(2^(6*k))^3 := by
    apply le_trans _ (Nat.pow_le_pow_left base 3)
    nlinarith only [Nat.zero_le (b^2), Nat.zero_le b]
  calc (b^3+1)^(2*b) ≤ ((2^(6*k))^3)^(2*b) := Nat.pow_le_pow_left base3 _
       _ = 2^((6*k)*3*(2*b)) := by simp only [←pow_mul,Nat.mul_assoc]
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
         nlinarith only [Nat.mul_le_mul_left k hb,hs])

end MostLikelyDelaunay.CountingLists
