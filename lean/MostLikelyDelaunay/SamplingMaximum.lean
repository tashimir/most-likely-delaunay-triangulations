-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SamplingHistogram

namespace MostLikelyDelaunay.SamplingMaximum

open SamplingMoments SamplingHistogram
open scoped BigOperators

variable {T : Type*} [Fintype T] [Nonempty T] [DecidableEq T]

noncomputable def maxError (p : T → ℝ) (n : ℕ) (xs : List T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t => |frequency n t xs - p t|)

theorem maxError_second_moment (p : T → ℝ) (total : ∑ a, p a = 1) (pos : ∀ a, 0 ≤ p a)
    {n : ℕ} (hn : 0 < n) :
    expect p n (fun xs => (maxError p n xs)^2) ≤ 1/n := by
  apply (expect_mono p pos n _ (energy p n) ?_).trans (energy_mean_le p total hn)
  intro xs _
  obtain ⟨t, _, eq⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
    (fun t => |frequency n t xs - p t|)
  rw [maxError, eq, sq_abs]
  exact squared_error_le_energy p n t xs

theorem maxError_mean (p : T → ℝ) (total : ∑ a, p a = 1) (pos : ∀ a, 0 ≤ p a)
    {n : ℕ} (hn : 0 < n) : expect p n (maxError p n) ≤ Real.sqrt (1 / n) := by
  let f := maxError p n
  let m := expect p n f
  have point (xs : List T) : 2*m * f xs ≤ (f xs)^2 + m^2 := by nlinarith [sq_nonneg (f xs-m)]
  have avg := expect_mono p pos n _ _ (fun xs _ => point xs)
  rw [expect_scale, expect_add, expect_const p total] at avg
  have bound := maxError_second_moment p total pos hn
  change expect p n (fun xs => (f xs)^2) ≤ _ at bound
  change 2*m*m ≤ expect p n (fun xs => (f xs)^2)+m^2 at avg
  apply Real.le_sqrt_of_sq_le
  nlinarith only [bound, avg]

omit [Fintype T] [Nonempty T] in
private theorem coordinate_change {n : ℕ} (hn : 0<n) (t a b : T) (l r : List T) :
    |frequency n t (l ++ a :: r) - frequency n t (l ++ b :: r)| ≤ 1/n := by
  have nh : (0 : ℝ)<n := by exact_mod_cast hn
  rw [frequency, frequency, ← sub_div, abs_div, abs_of_pos nh]
  apply div_le_div_of_nonneg_right _ nh.le
  by_cases ha : a=t <;> by_cases hb : b=t <;>
    simp [List.count_append, ha, hb, Nat.cast_add]

theorem maxError_change {n : ℕ} (hn : 0<n) (p : T → ℝ) (a b : T) (l r : List T) :
    |maxError p n (l ++ a :: r) - maxError p n (l ++ b :: r)| ≤ 1/n := by
  have oneSide (x y : T) : maxError p n (l ++ x :: r) ≤ 1/n + maxError p n (l ++ y :: r) := by
    apply Finset.sup'_le Finset.univ_nonempty
    intro t _
    let u := frequency n t (l ++ x :: r)
    let v := frequency n t (l ++ y :: r)
    have changeBound : |u-v| ≤ 1/n := coordinate_change hn t x y l r
    have selected : |v-p t| ≤ maxError p n (l ++ y :: r) :=
      Finset.le_sup' (fun t => |frequency n t (l ++ y :: r) - p t|) (Finset.mem_univ t)
    calc
      |u-p t| = |(u-v)+(v-p t)| := by congr 1; ring
      _ ≤ |u-v|+|v-p t| := abs_add_le _ _
      _ ≤ _ := add_le_add changeBound selected
  rw [abs_le]
  constructor <;> linarith only [oneSide a b, oneSide b a]

end MostLikelyDelaunay.SamplingMaximum
