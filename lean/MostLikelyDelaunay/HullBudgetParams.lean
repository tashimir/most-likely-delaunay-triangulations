-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullItemScale

namespace MostLikelyDelaunay.HullBudgetParams
open IncirclePolynomial

def U (m : ℕ) : ℕ := 100*(m+1)^2

def N (m : ℕ) : ℕ := 2*m+4

def k (m A : ℕ) : ℕ := HullScaleBudget.k (U m) m A

noncomputable def lam (m A : ℕ) : ℝ := 1/(2:ℝ)^k m A

noncomputable def beta (m A : ℕ) : ℝ := HullItemScale.beta (U m) m A

def q1 (m A : ℕ) : ℕ := HullItemScale.precision (U m) m A

noncomputable def gap (m A : ℕ) : ℝ := 1/(2:ℝ)^m*lam m A^2/8

theorem k_eq (m A : ℕ) : k m A = 16*((U m)^2+m+A.size+32) := rfl

theorem U_large (m : ℕ) : 100 ≤ U m := by
  have : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (by omega)
  unfold U; omega

theorem U_cast (m : ℕ) : (U m:ℝ) = 100*((m:ℝ)+1)^2 := by
  unfold U; push_cast; ring

theorem k_large (m A : ℕ) : 16*m+16*A.size+512 ≤ k m A := by
  rw [k_eq]; omega

theorem lam_pos (m A : ℕ) : 0 < lam m A := by
  unfold lam; positivity

theorem lam_le_one (m A : ℕ) : lam m A ≤ 1 := by
  unfold lam
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem lam_mul_le {m A x : ℕ} (hx : x ≤ A) : lam m A*x ≤ 1/8 := by
  have h1 : x < 2^A.size := lt_of_le_of_lt hx (Nat.lt_size_self A)
  have h2 : A.size+3 ≤ k m A := by have := k_large m A; omega
  have h3 : 8*x ≤ 2^k m A := by
    calc 8*x ≤ 8*2^A.size := by omega
      _ = 2^(A.size+3) := by rw [pow_add]; ring
      _ ≤ 2^k m A := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : (8:ℝ)*x ≤ (2:ℝ)^k m A := by exact_mod_cast h3
  unfold lam
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

theorem beta_eq (m A : ℕ) :
    beta m A = 1/((2:ℝ)^m*((2:ℝ)^k m A)^2*2^16*(N m:ℝ)^2) := rfl

theorem beta_pos (m A : ℕ) : 0 < beta m A := by
  rw [beta_eq]; unfold N; positivity

theorem quarter (m A : ℕ) : gap m A/4 = 2^11*(N m:ℝ)^2*beta m A := by
  rw [beta_eq]
  unfold gap lam
  have hN : (N m:ℝ) ≠ 0 := by unfold N; positivity
  field_simp
  ring

theorem tail_le (m A : ℕ) : 1/(2:ℝ)^q1 m A ≤ beta m A := by
  let n := 2*m+4
  have np : 0<(n:ℝ) := by dsimp [n]; positivity
  have nbits : (n:ℝ)≤(2:ℝ)^n.size := by exact_mod_cast (Nat.lt_size_self n).le
  change 1/(2:ℝ)^(m+2*k m A+16+2*n.size) ≤ 1/((2:ℝ)^m*((2:ℝ)^k m A)^2*2^16*(n:ℝ)^2)
  apply one_div_le_one_div_of_le (by positivity)
  rw [show 2*k m A=k m A*2 by omega,show 2*n.size=n.size*2 by omega]
  simp only [pow_add,pow_mul]
  gcongr

theorem beta_le (m A : ℕ) : beta m A ≤ 1/(2:ℝ)^m/2^16 := by
  rw [beta_eq]
  have h1 : (1:ℝ) ≤ ((2:ℝ)^k m A)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h2 : (1:ℝ) ≤ (N m:ℝ)^2 := one_le_pow₀ (by unfold N; norm_cast; omega)
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  have h3 : (2:ℝ)^m*2^16 ≤ (2:ℝ)^m*((2:ℝ)^k m A)^2*2^16 := by
    have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (2:ℝ)^m by positivity)
    nlinarith
  nlinarith [show (0:ℝ) ≤ (2:ℝ)^m*((2:ℝ)^k m A)^2*2^16 by positivity]

theorem beta_le_one (m A : ℕ) : beta m A ≤ 1 := by
  refine (beta_le m A).trans ?_
  rw [div_div, div_le_one (by positivity)]
  have : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  nlinarith

theorem q1_pos (m A : ℕ) : 0 < q1 m A := by
  unfold q1 HullItemScale.precision; omega

theorem q1_le (m A : ℕ) : q1 m A+3 ≤ 3*k m A := by
  have hs : (2*m+4).size ≤ 2*m+4 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hk := k_large m A
  change m+2*k m A+16+2*(2*m+4).size+3 ≤ 3*k m A
  omega

theorem threshold_le (m A : ℕ) : (2*m+6)+3 ≤ 3*k m A := by
  have hk := k_large m A
  omega

theorem limit_cast (m A : ℕ) :
    ((HullScaleBudget.limit (U m) m A:ℚ):ℝ) = 1/(1600*(U m:ℝ)*(k m A:ℝ)) := by
  simp [HullScaleBudget.limit, k]

theorem limit_le_one (m A : ℕ) : ((HullScaleBudget.limit (U m) m A:ℚ):ℝ) ≤ 1 := by
  exact_mod_cast (HullScaleBudget.limit_valid (U_large m) m A).2

theorem scale_room {m A q : ℕ} (hq : q+3 ≤ 3*k m A) {s : ℝ} (hs : 0 ≤ s)
    (hl : s ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ)) :
    s*((q:ℝ)+3) ≤ 1/((m:ℝ)+1) := by
  rw [limit_cast] at hl
  have kp : (0:ℝ) < k m A := by
    have := k_large m A; exact_mod_cast (show 0 < k m A by omega)
  have Up : (0:ℝ) < U m := by have := U_large m; exact_mod_cast (show 0 < U m by omega)
  have hq' : (q:ℝ)+3 ≤ 3*(k m A:ℝ) := by exact_mod_cast hq
  have h1 : s*(1600*(U m:ℝ)*k m A) ≤ 1 := (le_div_iff₀ (by positivity)).mp hl
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : s*((q:ℝ)+3)*((m:ℝ)+1) ≤ s*(3*k m A)*((m:ℝ)+1) := by gcongr
  have e3 : 3*((m:ℝ)+1) ≤ 1600*(U m:ℝ) := by rw [U_cast]; nlinarith
  have e2 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hs kp.le)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem shift_room {m A q : ℕ} (hq : q+3 ≤ 3*k m A) {s d : ℝ} (hs : 0 ≤ s)
    (hl : s ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ)) (hd : |d| ≤ 1/4) :
    s*(|d|+((q:ℝ)+2)) ≤ 1/((m:ℝ)+1) :=
  (mul_le_mul_of_nonneg_left (by linarith) hs).trans (scale_room hq hs hl)

theorem centre_room {m A q : ℕ} (hq : q+3 ≤ 3*k m A) {s : ℝ} (hs : 0 ≤ s)
    (hl : s ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ)) {c p : Point}
    (h1 : |c.1-p.1| ≤ s/2) (h2 : |c.2-p.2| ≤ s/2) :
    |c.1-p.1|+|s| * ((q:ℝ)+2) ≤ 1/((m:ℝ)+1) ∧ |c.2-p.2|+|s| * ((q:ℝ)+2) ≤ 1 := by
  have room := scale_room hq hs hl
  have one : 1/((m:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  rw [abs_of_nonneg hs]
  constructor <;> nlinarith

theorem canonical_budget (m A : ℕ) {e : ℝ} (he : e ≤ 2^10*(N m:ℝ)^2*beta m A) :
    (m+2:ℝ)*((m:ℝ)/2^q1 m A)+3*m*beta m A+e ≤ 1/(2:ℝ)^m*lam m A^2/32 := by
  have t := tail_le m A
  have b := beta_pos m A
  have g : 1/(2:ℝ)^m*lam m A^2/32 = 2^11*(N m:ℝ)^2*beta m A := by
    rw [← quarter]; unfold gap; ring
  rw [g]
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m:ℝ)/2^q1 m A ≤ m*beta m A := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left t hm
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ m+2 by linarith)
  have hN : (N m:ℝ) = 2*m+4 := by unfold N; push_cast; ring
  rw [hN] at he ⊢
  have key : ((m:ℝ)+2)*m+3*m ≤ 2^10*(2*m+4)^2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right key b.le
  linarith

theorem noncanonical_budget (m A : ℕ) {e : ℝ} (he : e ≤ 2^10*(N m:ℝ)^2*beta m A) :
    (m:ℝ)/2^(2*m+6)+1/(2:ℝ)^(m+5)+e ≤ 1/(2:ℝ)^m/16 := by
  have p : (0:ℝ) < (2:ℝ)^m := by positivity
  have l1 := lam_le_one m A
  have l0 := (lam_pos m A).le
  have g : 2^10*(N m:ℝ)^2*beta m A = 1/(2:ℝ)^m*lam m A^2/64 := by
    have := quarter m A; unfold gap at this; linarith
  have sq : lam m A^2 ≤ 1 := by nlinarith
  have hb : 2^10*(N m:ℝ)^2*beta m A ≤ 1/(2:ℝ)^m/64 := by
    rw [g]
    have := mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ 1/(2:ℝ)^m by positivity)
    linarith
  have bound : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  have my : (m:ℝ)*(1/(2:ℝ)^m) ≤ 1 := by rw [mul_one_div]; exact (div_le_one p).mpr bound
  have e1 : (2:ℝ)^(2*m+6) = (2:ℝ)^m*(2:ℝ)^m*64 := by
    rw [show 2*m+6=m+m+6 by omega, pow_add, pow_add]; norm_num
  have e2 : (2:ℝ)^(m+5) = (2:ℝ)^m*32 := by rw [pow_add]; norm_num
  have t1 : (m:ℝ)/2^(2*m+6) = (m*(1/(2:ℝ)^m))*(1/(2:ℝ)^m)/64 := by rw [e1]; ring
  have t2 : 1/(2:ℝ)^(m+5) = (1/(2:ℝ)^m)/32 := by rw [e2]; ring
  have y0 : (0:ℝ) ≤ 1/(2:ℝ)^m := by positivity
  have t3 := mul_le_mul_of_nonneg_right my y0
  rw [t1, t2]
  linarith

end MostLikelyDelaunay.HullBudgetParams
