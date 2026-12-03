-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SamplingGuarantees

namespace MostLikelyDelaunay.SamplingMoments

open scoped BigOperators

variable {T : Type*} [Fintype T]

def expect (p : T → ℝ) : ℕ → (List T → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => ∑ a, p a * expect p n (fun xs => f (a :: xs))

theorem expect_const (p : T → ℝ) (total : ∑ a, p a = 1) (n : ℕ) (c : ℝ) :
    expect p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expect, ih, ← Finset.sum_mul, total, one_mul]

theorem expect_add (p : T → ℝ) (n : ℕ) (f g : List T → ℝ) :
    expect p n (fun xs => f xs + g xs) = expect p n f + expect p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih (fun xs => f (_ :: xs)) (fun xs => g (_ :: xs)),
      mul_add, Finset.sum_add_distrib]

theorem expect_scale (p : T → ℝ) (n : ℕ) (c : ℝ) (f : List T → ℝ) :
    expect p n (fun xs => c * f xs) = c * expect p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih (fun xs => f (_ :: xs)), mul_left_comm _ c, Finset.mul_sum]

theorem expect_sum (p : T → ℝ) (n : ℕ) {I : Type*} [Fintype I] (f : I → List T → ℝ) :
    expect p n (fun xs => ∑ i, f i xs) = ∑ i, expect p n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih (fun i xs => f i (_ :: xs)), Finset.mul_sum]
    exact Finset.sum_comm

theorem expect_mono (p : T → ℝ) (pos : ∀ a, 0 ≤ p a) (n : ℕ) (f g : List T → ℝ)
    (h : ∀ xs, xs.length = n → f xs ≤ g xs) : expect p n f ≤ expect p n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (ih _ _ fun xs hn => h (a :: xs) (by simp [hn])) (pos a)

variable [DecidableEq T]

def deviation (p : T → ℝ) (t : T) (n : ℕ) (xs : List T) : ℝ :=
  xs.count t - (n : ℝ) * p t

private def inc (p : T → ℝ) (t a : T) : ℝ := (if a = t then 1 else 0) - p t

omit [Fintype T] in
private theorem step (p : T → ℝ) (a t : T) (n : ℕ) (xs : List T) :
    deviation p t (n + 1) (a :: xs) = deviation p t n xs + inc p t a := by
  by_cases h : a = t
  · subst a; simp [deviation, inc]; ring
  · simp [deviation, inc, h]; ring

private theorem inc_mean (p : T → ℝ) (total : ∑ a, p a = 1) (t : T) :
    (∑ a, p a * inc p t a) = 0 := by
  simp [inc, mul_sub, Finset.sum_sub_distrib, mul_ite, ← Finset.sum_mul, total]

private theorem inc_second (p : T → ℝ) (total : ∑ a, p a = 1) (t : T) :
    (∑ a, p a * (inc p t a)^2) = p t * (1-p t) := by
  have each (a : T) :
      p a * (inc p t a)^2 = (if a=t then p a * (1-2*p t) else 0) + p a*(p t)^2 := by
    by_cases h : a=t <;> simp [h, inc]
    ring
  simp only [each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul, total, one_mul]
  ring

theorem deviation_mean (p : T → ℝ) (total : ∑ a, p a = 1) (t : T) (n : ℕ) :
    expect p n (deviation p t n) = 0 := by
  induction n with
  | zero => simp [expect, deviation]
  | succ n ih =>
    simp only [expect, step, expect_add p n (deviation p t n) (fun _ => _),
      expect_const p total, ih, zero_add]
    exact inc_mean p total t

theorem deviation_second (p : T → ℝ) (total : ∑ a, p a = 1) (t : T) (n : ℕ) :
    expect p n (fun xs => (deviation p t n xs)^2) = n * (p t * (1-p t)) := by
  induction n with
  | zero => simp [expect, deviation]
  | succ n ih =>
    have next (a : T) :
        expect p n (fun xs => (deviation p t (n+1) (a :: xs))^2) =
        n*(p t*(1-p t)) + (inc p t a)^2 := by
      have expand (xs : List T) :
          (deviation p t (n+1) (a :: xs))^2 =
          ((deviation p t n xs)^2 + (2*inc p t a) * deviation p t n xs) + (inc p t a)^2 := by
        rw [step]; ring
      simp only [expand, expect_add p n (fun xs => (deviation p t n xs)^2 +
        (2*inc p t a)*deviation p t n xs) (fun _ => _),
        expect_add p n (fun xs => (deviation p t n xs)^2) (fun xs => (2*inc p t a)*deviation p t n xs),
        expect_scale, deviation_mean p total, mul_zero, add_zero, expect_const p total, ih]
    simp only [expect, next, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul,
      inc_second p total, Nat.cast_succ]
    ring

end MostLikelyDelaunay.SamplingMoments
