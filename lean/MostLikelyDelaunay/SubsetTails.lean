-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MostLikelyDelaunay.SubsetTails

def tail {ι : Type*} (s : Finset ι) (k : ℕ) (z : ℝ) : ℝ :=
  ∑ T ∈ s.powerset with k ≤ T.card, z^T.card

theorem full_sum {ι : Type*} (s : Finset ι) (z : ℝ) : tail s 0 z = (1+z)^s.card := by
  have h := Finset.prod_one_add (f := fun _ : ι => z) s
  simpa [tail] using h.symm

private theorem tail_succ_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (k : ℕ) (z : ℝ) :
    tail (insert i s) (k+1) z = tail s (k+1) z + z * tail s k z := by
  unfold tail
  simp only [Finset.sum_filter]
  rw [Finset.sum_powerset_insert hi, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hn : i ∉ T := fun h => hi ((Finset.mem_powerset.mp hT) h)
  rw [Finset.card_insert_of_notMem hn]
  by_cases hk : k ≤ T.card <;> simp [hk, pow_succ, mul_comm]

private theorem polynomial_tails {ι : Type*} (s : Finset ι) {z : ℝ} (hz : 0 ≤ z) :
    tail s 1 z ≤ s.card*z*(1+z)^s.card ∧ tail s 2 z ≤ (s.card*z)^2*(1+z)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tail, Finset.sum_filter]
  | @insert i s hi ih =>
    let n : ℝ := s.card
    let P : ℝ := (1+z)^s.card
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hP : 0 ≤ P := pow_nonneg (by linarith) _
    have hP' : P ≤ (1+z)^(insert i s).card := by
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      exact le_mul_of_one_le_right hP (by linarith)
    have hn1 : ((insert i s).card : ℝ) = n+1 := by simp [Finset.card_insert_of_notMem hi, n]
    obtain ⟨ih1,ih2⟩ := ih
    change tail s 1 z ≤ n*z*P at ih1
    change tail s 2 z ≤ (n*z)^2*P at ih2
    constructor
    · rw [tail_succ_insert hi 0, full_sum, hn1]
      calc
        _ ≤ n*z*P + z*P := add_le_add ih1 le_rfl
        _ = (n+1)*z*P := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP' (by positivity)
    · rw [tail_succ_insert hi 1, hn1]
      calc
        _ ≤ (n*z)^2*P + z*(n*z*P) := add_le_add ih2 (mul_le_mul_of_nonneg_left ih1 hz)
        _ ≤ ((n+1)*z)^2*P := by
          nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ n+1 by linarith) (sq_nonneg z)) hP]
        _ ≤ _ := mul_le_mul_of_nonneg_left hP' (sq_nonneg _)

private theorem binomial_le_exp (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (1+z)^n ≤ Real.exp (n*z) := by
  calc
    (1+z)^n ≤ (Real.exp z)^n :=
      pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp z]) n
    _ = Real.exp (n*z) := (Real.exp_nat_mul z n).symm

theorem nonempty_bound {ι : Type*} (s : Finset ι) {z : ℝ} (hz : 0 ≤ z) :
    (∑ T ∈ s.powerset with 1 ≤ T.card, z^T.card) ≤ s.card*z*Real.exp (s.card*z) := by
  exact (polynomial_tails s hz).1.trans
    (mul_le_mul_of_nonneg_left (binomial_le_exp _ z hz) (by positivity))

theorem at_least_two_bound {ι : Type*} (s : Finset ι) {z : ℝ} (hz : 0 ≤ z) :
    (∑ T ∈ s.powerset with 2 ≤ T.card, z^T.card) ≤ (s.card*z)^2*Real.exp (s.card*z) := by
  exact (polynomial_tails s hz).2.trans
    (mul_le_mul_of_nonneg_left (binomial_le_exp _ z hz) (sq_nonneg _))

end MostLikelyDelaunay.SubsetTails
