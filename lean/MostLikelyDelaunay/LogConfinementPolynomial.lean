-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.LogConfinementProbability
import Mathlib.Algebra.Polynomial.Eval.Degree

open MeasureTheory Set Polynomial

namespace MostLikelyDelaunay.LogConfinement

private theorem polynomial_bound (p : Polynomial ℝ) : ∃ C k : ℕ,
    ∀ n : ℕ, 1≤n → p.eval (n:ℝ) ≤ (C:ℝ)*(n:ℝ)^k := by
  refine p.induction_on' (fun p q hp hq => ?_) (fun k a => ?_)
  · obtain ⟨C,i,hp⟩ := hp
    obtain ⟨D,j,hq⟩ := hq
    refine ⟨C+D,max i j,fun n hn => ?_⟩
    have h : (1:ℝ)≤n := by exact_mod_cast hn
    rw [eval_add,Nat.cast_add,add_mul]
    exact add_le_add ((hp n hn).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left ..)) (by positivity)))
      ((hq n hn).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_right ..)) (by positivity)))
  · refine ⟨⌈a⌉₊,k,fun n _ => ?_⟩
    rw [eval_monomial]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem probability_iff_polynomial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X) :
    TailLaw (tail μ X) ↔ ∃ p : Polynomial ℝ, ∀ n : ℕ, 1≤n →
      1/2 ≤ allInside μ X n ((2:ℝ)^(p.eval (n:ℝ))) := by
  rw [probability_iff_monomial μ hm]
  constructor
  · rintro ⟨B,k,_,_,h⟩
    refine ⟨(Polynomial.C (B:ℝ)*Polynomial.X)^k,fun n hn => ?_⟩
    simp only [eval_pow,eval_mul,eval_C,eval_X]
    have u := h n hn
    rw [← Real.rpow_natCast (2:ℝ) ((B*n)^k),Nat.cast_pow,Nat.cast_mul] at u
    exact u
  · rintro ⟨p,h⟩
    obtain ⟨C,k,H⟩ := polynomial_bound p
    let B := C+1
    refine ⟨B,k+1,by dsimp [B]; omega,by omega,fun n hn => ?_⟩
    apply (h n hn).trans (allInside_mono μ X n ?_)
    rw [← Real.rpow_natCast (2:ℝ) ((B*n)^(k+1))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    apply (H n hn).trans
    have hp : C*n^k≤(B*n)^(k+1) := by
      have nr : n≤B*n := Nat.le_mul_of_pos_left n (by dsimp [B]; omega)
      have cr : C≤B*n := (show C≤B by dsimp [B]; omega).trans (Nat.le_mul_of_pos_right _ hn)
      rw [pow_succ']
      exact Nat.mul_le_mul cr (Nat.pow_le_pow_left nr k)
    exact_mod_cast hp

end MostLikelyDelaunay.LogConfinement
