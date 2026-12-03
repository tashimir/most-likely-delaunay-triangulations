-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullRationalTuning

set_option maxHeartbeats 600000

namespace MostLikelyDelaunay.HullScaleBudget

def work (U m A : ℕ) := U^2+m+A.size+32
def k (U m A : ℕ) := 16*work U m A
def limit (U m A : ℕ) : ℚ := 1/(1600*U*k U m A)
def target (U m A a : ℕ) : ℚ := a/2^k U m A

theorem limit_valid {U : ℕ} (large : 100≤U) (m A : ℕ) :
    0<limit U m A ∧ limit U m A≤1 := by
  have u : 1≤U := by omega
  have w : 1≤k U m A := by unfold k work; omega
  have ur : (1:ℚ)≤U :=by exact_mod_cast u
  have wr : (1:ℚ)≤k U m A :=by exact_mod_cast w
  have pos : (0:ℚ)<1600*U*k U m A := by positivity
  refine ⟨one_div_pos.mpr pos,(div_le_one pos).mpr ?_⟩
  nlinarith [mul_le_mul ur wr (by norm_num : (0:ℚ)≤1) (by linarith)]

theorem bracket {U m A a : ℕ} (large : 100≤U) (ha : a≤A) :
    (target U m A a:ℝ) ≤ (limit U m A:ℝ)/(2:ℝ)^((3*U+5)^2+14) := by
  let w:=work U m A
  let r:=(3*U+5)^2+14
  have ub : U≤2^U := (Nat.lt_two_pow_self (n:=U)).le
  have ab : a≤2^A.size := ha.trans (Nat.lt_size_self A).le
  have kb : k U m A ≤ 2^(4+w) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 16 (Nat.lt_two_pow_self (n:=w)).le
  have budget : 11+U+(4+w)+A.size+r ≤ k U m A :=by
    have grow:=Nat.mul_le_mul_right U large
    dsimp [k,work,r,w]
    nlinarith
  have sm : 1600*U*k U m A*a*2^r ≤ 2^k U m A :=by
    have m1:=Nat.mul_le_mul (show 1600≤2^11 by decide) ub
    have m2:=Nat.mul_le_mul m1 kb
    have m3:=Nat.mul_le_mul m2 ab
    have m4:=Nat.mul_le_mul_right (2^r) m3
    simp only [←pow_add] at m4
    exact m4.trans (Nat.pow_le_pow_right (by decide) budget)
  have realBound : (1600:ℝ)*U*k U m A*a*2^r ≤ 2^k U m A :=by exact_mod_cast sm
  have uk : 0<U :=by omega
  have kk : 0<k U m A :=by unfold k work; omega
  simp only [target,limit,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_mul]
  let K:= k U m A
  have Upos : (0:ℝ)<U:=by exact_mod_cast uk
  have Kpos : (0:ℝ)<K:=by exact_mod_cast kk
  change (a:ℝ)/2^K ≤ (1/(1600*(U:ℝ)*K))/2^r
  apply (le_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) r)).mpr
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) Upos) Kpos)).mpr
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) K)]
  change (1600:ℝ)*U*K*a*2^r ≤ 2^K at realBound
  linarith only [realBound]

end MostLikelyDelaunay.HullScaleBudget
