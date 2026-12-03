-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.NormalSampler
import MostLikelyDelaunay.TaylorEvaluation

namespace MostLikelyDelaunay.NormalWork
open NormalSearch NormalSampler NormalQuantiles NormalScale
open TaylorBounds (degree)
open TaylorEvaluation PlacementCostExpr RationalClearanceBits

def work (A : ℚ→ℚ) (price : ℚ→ℕ) (v τ : ℚ) (K s : ℕ) (a : ℤ) : ℕ→ℕ
  | 0 => 0
  | n+1 =>
    let r:=Dyadic.value ⟨a,s⟩
    let y:=A r
    price r + (if |y-v|≤τ then 0 else if y<v then work A price v τ K (s+1) (2*a+K) n
      else work A price v τ K (s+1) (2*a-K) n)

private theorem argument {a : ℤ} {K s : ℕ} (fits : |a|+(K:ℤ)≤K*2^s) :
    bounded (Dyadic.value ⟨a,s⟩) (K+s+s) := by
  have ab : a.natAbs≤K*2^s:=by
    exact_mod_cast (show (a.natAbs:ℤ)≤(K:ℤ)*2^s by rw [Int.natCast_natAbs];linarith)
  have num : bounded (a:ℚ) (K+s) := by
    simp only [bounded,RationalClearance.height,Rat.num_intCast,Rat.den_intCast,max_le_iff,pow_add]
    exact ⟨ab.trans (Nat.mul_le_mul_right (2^s) Nat.lt_two_pow_self.le),
      Nat.one_le_of_lt (by positivity)⟩
  have den : bounded ((2:ℚ)^s) s := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using nat_bounded (show (2:ℕ)^s≤2^s from le_rfl)
  exact divide num den

theorem work_bound (A : ℚ→ℚ) (price : ℚ→ℕ) (v τ : ℚ) (K s : ℕ) (a : ℤ) (n U L : ℕ)
    (limit : s+n≤L) (fits : |a|+(K:ℤ)≤K*2^s)
    (cap : ∀ r : ℚ, bounded r (K+L+L) → price r≤U) :
    work A price v τ K s a n ≤ n*U := by
  induction n generalizing s a with
  | zero=>simp [work]
  | succ n ih=>
    have loc:=argument fits
    have hs : s≤L := by omega
    have hprice := cap _ (loc.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have up : |2*a+(K:ℤ)|+K≤K*2^(s+1) := by
      have h:=abs_add_le (2*a) (K:ℤ)
      rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2),abs_of_nonneg (Int.natCast_nonneg K)] at h
      rw [pow_succ];linarith
    have down : |2*a-(K:ℤ)|+K≤K*2^(s+1) := by
      have h:=abs_sub (2*a) (K:ℤ)
      rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2),abs_of_nonneg (Int.natCast_nonneg K)] at h
      rw [pow_succ];linarith
    simp only [work,Nat.succ_mul]
    split
    · omega
    · split
      · have h:=ih _ _ (by omega) up
        omega
      · have h:=ih _ _ (by omega) down
        omega

def cdfMeter (q : ℕ) (r : ℚ) :=
  binaryEval (quotient (degree (normBound q)+1) (normBound q) r)

theorem meter_correct (q : ℕ) (r : ℚ) : (cdfMeter q r).val = evaluator q r := by
  obtain ⟨h,_⟩:=binaryEval_spec (quotient (degree (normBound q)+1) (normBound q) r)
  exact h.trans (by simp only [quotient,val,Op.value,eval_spec];rfl)

theorem all_cdf_calls (q j : ℕ) :
    let D:=depth q
    let B:=normBound q
    let n:=degree B+1
    let N:=2*(4*n^2+6*n+1)+5
    let W:=cutoff q+D+D+B+2*n+3
    work (evaluator q) (fun r=>(cdfMeter q r).cost) (target q j) (1/(8*(q:ℚ)))
      (cutoff q) 0 0 D ≤ D*(N*tick (N*(W+1)+1)) := by
  dsimp only
  apply work_bound _ _ _ _ _ _ _ _ _ (depth q) (by omega) (by simp)
  intro r boundedR
  apply (quotient_bit_evaluation _ _ _ r boundedR).2

end MostLikelyDelaunay.NormalWork
