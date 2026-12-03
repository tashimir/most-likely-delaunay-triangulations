-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.NormalCDF
import MostLikelyDelaunay.NormalSearch
import Mathlib.Data.Nat.Size

namespace MostLikelyDelaunay.NormalQuantiles
open NormalSearch NormalCDF

def cutoff (q : ℕ) := q.size+2
def depth (q : ℕ) := 2*q.size+6
def target (q j : ℕ) : ℚ := ((j:ℚ)+1/2)/q
def representative (A : ℚ→ℚ) (q j : ℕ) :=
  search A (target q j) (1/(8*(q:ℚ))) (cutoff q) 0 0 (depth q)

private theorem narrow (q : ℕ) (hq : 0<q) :
    radius (cutoff q) (depth q)≤1/(8*(q:ℝ)) := by
  let b:=q.size
  have h : q < 2^b := Nat.lt_size_self _
  have u : b+2≤2^(b+2):=Nat.lt_two_pow_self.le
  have bound : 8*q*(b+2)≤2^(2*b+6) := calc
    _ ≤ 8*2^b*2^(b+2) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h.le) u
    _ ≤ 2^(2*b+6) := by rw [show 2*b+6=b+(b+2)+4 by omega,pow_add (2:ℕ) (b+(b+2)) 4,pow_add (2:ℕ) b (b+2)]; nlinarith
  unfold radius
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul,mul_comm]
  change 8*(q:ℝ)*((b+2:ℕ):ℝ) ≤ (2:ℝ)^(2*b+6)
  exact_mod_cast bound

theorem interior {q : ℕ} (hq : 2≤q) (j : Fin q) (A : ℚ→ℚ)
    (hA : ∀ r : ℚ, |(r:ℝ)|≤cutoff q → |(A r:ℝ)-phi r|≤1/(16*(q:ℝ))) :
    let r:=(representative A q j).point.value
    (j:ℝ)/q < phi r ∧ phi r < ((j:ℝ)+1)/q := by
  let b:=q.size
  have hq' : (0:ℝ)<q:=by exact_mod_cast (by omega : 0<q)
  have hb : 0<b:=by
    have h:=Nat.lt_size_self q
    change q<2^b at h
    by_contra! z
    simp [show b=0 by omega] at h
    omega
  have length : (q:ℝ)≤(2:ℝ)^b:=by exact_mod_cast (Nat.lt_size_self q).le
  have ts:=bracket b hb
  have smallTail : 1/(8*(2:ℝ)^b) ≤ 1/(8*(q:ℝ)) := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have middle : ((target q j:ℚ):ℝ)=((j:ℝ)+1/2)/q:=by simp [target]
  have jl : (0:ℝ)≤j.val:=by positivity
  have ju : (j:ℝ)+1≤q:=by exact_mod_cast j.isLt
  have gl : 1/(8*(q:ℝ))≤((j:ℝ)+1/2)/q := by field_simp;linarith
  have gu : ((j:ℝ)+1/2)/q≤1-1/(8*(q:ℝ)) := by field_simp;linarith
  have start : (cutoff q:ℝ)=(b:ℝ)+2:=by simp [cutoff,b]
  have x0 : x 0 0=0:=by simp [x,Dyadic.value]
  have rad0 : radius (cutoff q) 0=(cutoff q:ℝ):=by simp [radius]
  have approx:=accuracy phi A (target q j) (1/(8*(q:ℚ))) (1/(16*(q:ℝ)))
    (by push_cast;gcongr;norm_num) (cutoff q) hA lipschitz 0 0 (depth q)
    (by rw [x0,rad0,abs_zero,zero_add])
    (by rw [x0,rad0,zero_sub,start,middle];exact ts.1.trans (smallTail.trans gl))
    (by rw [x0,rad0,zero_add,start,middle];linarith only [ts.2,smallTail,gu])
    (by rw [Nat.zero_add];push_cast;exact (narrow q (by omega)).trans (le_add_of_nonneg_right (by positivity)))
  change |phi ((representative A q j).point.value : ℚ)-(target q j:ℚ)|≤_ at approx
  rw [middle,abs_le] at approx
  push_cast at approx
  dsimp only
  constructor <;> (field_simp at approx ⊢;linarith)

theorem word_bounds (q j : ℕ) (A : ℚ→ℚ) :
    let z:=representative A q j
    z.queries≤depth q ∧ z.point.num.natAbs.size≤3*q.size+8 ∧
    (2^z.point.level : ℕ).size≤depth q+1 := by
  have h:=budget A (target q j) (1/(8*(q:ℚ))) (cutoff q) 0 0 (depth q) (by simp)
  change (representative A q j).queries≤_ ∧ (representative A q j).point.level≤0+depth q ∧ _ at h
  let z:=representative A q j
  have lev : z.point.level≤depth q := by simpa only [zero_add] using h.2.1
  have raw : |z.point.num|+(cutoff q:ℤ) ≤ (cutoff q:ℤ)*2^z.point.level:=h.2.2
  have ab : z.point.num.natAbs≤cutoff q*2^z.point.level:=by
    exact_mod_cast (show (z.point.num.natAbs:ℤ)≤(cutoff q:ℤ)*2^z.point.level by rw [Int.natCast_natAbs];linarith)
  have m:=Nat.mul_lt_mul_of_pos_right (show cutoff q<2^(cutoff q) from Nat.lt_two_pow_self) (by positivity : 0<2^z.point.level)
  have lt:=ab.trans_lt m
  rw [←pow_add] at lt
  refine ⟨h.1,Nat.size_le.mpr (lt.trans_le (Nat.pow_le_pow_right (by decide) ?_)),?_⟩
  · change q.size+2+z.point.level ≤ 3*q.size+8
    unfold depth at lev
    omega
  · apply Nat.size_le.mpr
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le lev)

end MostLikelyDelaunay.NormalQuantiles
