-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianFourSites
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
namespace MostLikelyDelaunay.CountingComparison
noncomputable section

private theorem index_bound (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have one : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ,pow_succ];linarith

theorem factorial_dominates (A B : ℝ) (ha : 0<A) (hb : 0≤B) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,A*(n:ℝ)^k*B^n < n.factorial := by
  let b : ℝ := 2^k*B
  have decay := (FloorSemiring.tendsto_pow_div_factorial_atTop b).eventually_lt_const
    (show (0:ℝ)<1/A by positivity)
  filter_upwards [decay] with n hn
  have fact : (0:ℝ)<n.factorial := by exact_mod_cast n.factorial_pos
  have bound : (n:ℝ)^k * B^n ≤ b^n := by
    rw [show b^n=((2:ℝ)^n)^k*B^n by simp only [b,mul_pow,←pow_mul,Nat.mul_comm k n]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (index_bound n) _) (pow_nonneg hb _)
  have x := (div_lt_div_iff₀ fact ha).mp hn
  exact (by linarith only [mul_le_mul_of_nonneg_left bound ha.le,x] : A*n^k*B^n < n.factorial)

private theorem pred_floor (n : ℕ) (hn : 0<n) :
    ((n-1).factorial : ℝ)*(n:ℝ)=(n.factorial:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.add_one_sub_one,Nat.factorial_succ,Nat.cast_succ,Nat.cast_mul];ring

theorem thresholds {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      2*n*(16*C)^n < (n.factorial:ℝ) ∧
      (n:ℝ)^3/(n.factorial:ℝ)^3 < 1/(2*n.factorial*C^n) ∧
      (n:ℝ)^3/(n.factorial:ℝ)^3 < 16^n/((n.factorial:ℝ)*(n-1).factorial) ∧
      (n:ℝ)^3/(n.factorial:ℝ)^3 < 1/((n-1).factorial:ℝ) := by
  have c : 0<C := lt_of_lt_of_le zero_lt_one hc
  filter_upwards [factorial_dominates 2 (16*C) (by norm_num) (by positivity) 1,
    factorial_dominates 2 C (by norm_num) c.le 3,
    factorial_dominates 1 1 (by norm_num) (by norm_num) 3] with n gap rare loose
  simp only [pow_one] at gap
  simp only [one_mul,one_pow,mul_one] at loose
  have one : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have f : (0:ℝ)<n.factorial := by linarith
  have pred : (0:ℝ)<(n-1).factorial := by exact_mod_cast (n-1).factorial_pos
  have lp : ((n-1).factorial:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le (Nat.sub_le n 1)
  have g := pow_pos c n
  have six : 1 ≤ (16:ℝ)^n := one_le_pow₀ (by norm_num)
  have cube : (n.factorial:ℝ)^2 ≤ n.factorial^3 := by
    simpa [pow_succ] using (le_mul_of_one_le_right (sq_nonneg (n.factorial:ℝ)) one)
  refine ⟨gap,(div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_lt_div_iff₀ (by positivity) pred).mpr ?_⟩
  · have step := mul_lt_mul_of_pos_right rare f
    nlinarith only [step,cube]
  · calc (n:ℝ)^3*(n.factorial*(n-1).factorial) <
          (n.factorial:ℝ)*(n.factorial*n.factorial) := by
              exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg loose
                (mul_le_mul_of_nonneg_left lp f.le) (by positivity) f.le
         _ ≤ 16^n*(n.factorial:ℝ)^3 := by nlinarith only [mul_le_mul_of_nonneg_right six (pow_nonneg f.le 3)]
  · have e:=mul_lt_mul_of_pos_right loose pred
    nlinarith only [e,mul_le_mul_of_nonneg_left lp f.le,cube]

theorem exponential_ratio {C : ℝ} (hc : 0<C) {n : ℕ} (hn : 1≤n) :
    6*(16*C)^n / ((n-1).factorial:ℝ) ≤ Real.exp (-(n:ℝ)*Real.log n + (1+Real.log (192*C))*n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have fact : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have six : (6:ℝ) ≤ 6^n := by simpa using pow_le_pow_right₀ (a:=(6:ℝ)) (by norm_num) hn
  have num : 6*(n:ℝ)≤12^n := by
    rw [show (12:ℝ)^n=6^n*2^n by rw [←mul_pow];norm_num]
    exact mul_le_mul six (index_bound n) np.le (by positivity)
  have w := Real.pow_div_factorial_le_exp (x := (n:ℝ)) (by positivity) n
  have expr : Real.exp (-(n:ℝ)*Real.log n + (1+Real.log (192*C))*n) =
      Real.exp n * (192*C)^n / (n:ℝ)^n := by
    rw [show -(n:ℝ)*Real.log n + (1+Real.log (192*C))*n =
      (n + n*Real.log (192*C)) - n*Real.log n by ring,Real.exp_sub,Real.exp_add,
      ←Real.log_pow,←Real.log_pow,Real.exp_log (by positivity),Real.exp_log (by positivity)]
  rw [expr]
  have pred := pred_floor n (by omega)
  calc 6*(16*C)^n / ((n-1).factorial:ℝ) = (6*n)*(16*C)^n / n.factorial := by
         rw [←pred];field_simp
       _ ≤ (192*C)^n/n.factorial := by
         rw [show (192*C)^n=12^n*(16*C)^n by rw [←mul_pow];ring]
         exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right num (by positivity)) fact.le
       _ ≤ _ := by
         apply (div_le_div_iff₀ fact (pow_pos np n)).mpr
         have h := (div_le_iff₀ fact).mp w
         nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤(192*C)^n by positivity)]

end
end MostLikelyDelaunay.CountingComparison
