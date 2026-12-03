-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace MostLikelyDelaunay.TaylorBounds
open scoped BigOperators
open Set

noncomputable def partialExp (k : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), z^i / (i.factorial : ℝ)

theorem negative_error (k : ℕ) (w : ℝ) (hw : 0≤w) :
    |Real.exp (-w)-partialExp k (-w)| ≤ w^(k+1)/((k+1).factorial : ℝ) := by
  rcases hw.eq_or_lt with h|h
  · subst w
    simp [partialExp,zero_pow_eq,ite_div]
  · have ne : (0:ℝ)≠-w := by linarith
    have der (j : ℕ) : iteratedDeriv j Real.exp=Real.exp := by
      rw [iteratedDeriv_eq_iterate,Real.iter_deriv_exp]
    have jet (j : ℕ) : iteratedDerivWithin j Real.exp (uIcc 0 (-w)) 0=1 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne) Real.contDiff_exp.contDiffAt left_mem_uIcc,der,Real.exp_zero]
    have poly : taylorWithinEval Real.exp k (uIcc 0 (-w)) 0 (-w)=partialExp k (-w) := by
      rw [taylor_within_apply]
      simp [partialExp,jet,div_eq_mul_inv,mul_comm]
    obtain ⟨u,hu,eq⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=k) ne Real.contDiff_exp.contDiffOn
    rw [poly,der,sub_zero] at eq
    have hu0 : u ≤ 0 := by
      rw [Set.uIoo_of_ge (by linarith : -w≤0)] at hu
      exact hu.2.le
    rw [eq,abs_div,abs_mul,abs_pow,abs_neg,abs_of_nonneg hw,abs_of_pos (Real.exp_pos u),
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr hu0)) (by positivity)

def degree (K : ℕ) := 2*K^2+2*K+7

theorem cutoff (K q : ℕ) (hq : q≤2^K) {w : ℝ} (hw : 0≤w) (bound : w≤(K:ℝ)^2/2) :
    |Real.exp (-w)-partialExp (degree K) (-w)| * (K:ℝ) * (128*q) ≤ 1 := by
  let n := degree K+1
  have basic : (2:ℝ)^n*(w^n/(n.factorial:ℝ))≤Real.exp (2*w) := by
    convert Real.pow_div_factorial_le_exp (2*w) (by positivity : 0≤2*w) n using 1
    rw [mul_pow];ring
  have ex : Real.exp (2*w) ≤ (2:ℝ)^(2*K^2) := by
    calc
      _ ≤ Real.exp ((K:ℝ)^2*1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)^(K^2) := by rw [←Real.exp_nat_mul];push_cast;rfl
      _ ≤ ((2:ℝ)^2)^(K^2) := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
      _ = _ := (pow_mul ..).symm
  have err := negative_error (degree K) w hw
  have hn : (2:ℝ)^n=(2:ℝ)^(2*K^2)*((2:ℝ)^(2*K)*256) := by
    dsimp [n,degree]
    rw [show 2*K^2+2*K+7+1=2*K^2+(2*K+8) by omega,pow_add,pow_add]
    norm_num
  have hcut : (w^n/(n.factorial:ℝ))*((2:ℝ)^(2*K)*256) ≤ 1 := by
    apply le_of_mul_le_mul_left (a:=(2:ℝ)^(2*K^2)) _ (by positivity)
    calc
      _ = (2:ℝ)^n * (w^n/(n.factorial:ℝ)) := by rw [hn]; ring
      _ ≤ (2:ℝ)^(2*K^2) * 1 := by simpa using basic.trans ex
  have hK : (K:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=K)))
  have hQ : (q:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast hq
  have hc : (K:ℝ)*(128*q) ≤ (2:ℝ)^(2*K)*256 := by
    rw [show 2*K=K+K by omega,pow_add]
    nlinarith only [mul_le_mul hK hQ (Nat.cast_nonneg q) (by positivity : 0≤(2:ℝ)^K),
      mul_nonneg (by positivity : 0≤(2:ℝ)^K) (by positivity : 0≤(2:ℝ)^K)]
  rw [mul_assoc]
  exact (mul_le_mul err hc (by positivity) (by positivity)).trans hcut

end MostLikelyDelaunay.TaylorBounds
