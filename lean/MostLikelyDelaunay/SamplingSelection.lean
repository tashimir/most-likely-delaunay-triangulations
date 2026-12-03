-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.SamplingHistogram

namespace MostLikelyDelaunay.SamplingSelection

open SamplingMoments SamplingHistogram
open scoped BigOperators

theorem probability_of_word {T : Type*} [Fintype T] [DecidableEq T] (p : T → ℝ)
    (total : ∑ a, p a = 1) (ys : List T) :
    expect p ys.length (fun xs => if xs = ys then 1 else 0) = (ys.map p).prod := by
  induction ys with
  | nil => simp [expect]
  | cons y ys ih =>
    have branch (a : T) :
        expect p ys.length (fun xs => if a :: xs = y :: ys then 1 else 0) =
        if a=y then (ys.map p).prod else 0 := by
      by_cases h : a=y
      · subst a; simpa using ih
      · simp [h, expect_const p total]
    simp only [List.length_cons, expect, branch, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, List.map_cons, List.prod_cons]

open Classical in

theorem additive_failure {T : Type*} [Fintype T] [DecidableEq T] (p : Option T → ℝ)
    (total : ∑ a, p a = 1) (pos : ∀ a, 0 ≤ p a) (trueProb : T → ℝ)
    (fallback target : T) {ε : ℝ} (hε : 0 < ε)
    (rounding : ∀ t, |trueProb t - p (some t)| ≤ ε/4) {n : ℕ} (hn : 0 < n) :
    expect p n (fun xs => if trueProb (EmpiricalSelection.validMode xs fallback) < trueProb target - ε
      then 1 else 0) ≤ 16 / ((n : ℝ) * ε^2) := by
  classical
  have dom : expect p n (fun xs => if trueProb (EmpiricalSelection.validMode xs fallback) <
      trueProb target-ε then 1 else 0) ≤ failure p n (ε/4) := by
    apply expect_mono p pos n
    intro xs len
    by_cases all : ∃ t, ε/4 < |frequency n t xs - p t|
    · simp only [all, ite_true]
      split <;> norm_num
    · simp only [all, ite_false]
      have good (t : T) : |p (some t) - (xs.count (some t) : ℝ) / xs.length| ≤ ε/4 := by
        rw [abs_sub_comm, len]
        have same (ys : List (Option T)) :
            @List.count (Option T) instBEqOfDecidableEq (some t) ys = ys.count (some t) := by
          induction ys with
          | nil => rfl
          | cons a ys ih =>
            by_cases ha : a = some t
            · subst a; simpa using ih
            · simpa [ha] using ih
        exact le_of_not_gt fun h => all ⟨some t, by simpa only [frequency, same] using h⟩
      have bound := SamplingGuarantees.additive xs fallback trueProb (fun t => p (some t))
        ε target rounding good
      simp only [not_lt_of_ge bound, ite_false, le_refl]
  apply dom.trans
  calc
    failure p n (ε/4) ≤ 1 / ((n : ℝ)*(ε/4)^2) :=
      failure_bound p total pos hn (by positivity)
    _ = 16 / ((n : ℝ)*ε^2) := by
      have nh : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring

end MostLikelyDelaunay.SamplingSelection
