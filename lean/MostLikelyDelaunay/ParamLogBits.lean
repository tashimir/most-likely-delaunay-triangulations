-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ParamBinary

namespace MostLikelyDelaunay.ParamLogBits
open FaceCost ParamBinary ParamArithmetic RationalClearance RationalClearanceBits
open BitArithmeticWords
open scoped ParamArithmetic

def count (w : ℕ) : ℕ→ℕ→Meter ℕ
  | 0,_=>⟨0,w+2⟩
  | k+1,n=>
    if n≤1 then ⟨0,w+2⟩ else
    let a:=count w k ((n+1)/2)
    ⟨a.val+1,a.cost+10*(w+2)⟩

theorem count_spec (w k n : ℕ) (h : Nat.clog 2 n≤k) :
    (count w k n).val=Nat.clog 2 n ∧ (count w k n).cost≤(k+1)*(10*(w+2)) := by
  induction k generalizing n with
  | zero=>
    have hz:Nat.clog 2 n=0:=by omega
    simpa only [count,hz,zero_add,one_mul,true_and] using (show w+2≤10*(w+2) by omega)
  | succ k ih=>
    rw [count];split
    · next base=>
      refine ⟨(Nat.clog_of_right_le_one base 2).symm,?_⟩
      change w+2≤(k+1+1)*(10*(w+2));rw [Nat.succ_mul (k+1)];omega
    · next large=>
      have eq:=Nat.clog_of_one_lt (by decide : 1<2) (Nat.lt_of_not_ge large)
      rw [show n+2-1=n+1 by omega] at eq
      have rr:=ih ((n+1)/2) (by omega)
      change (count w k ((n+1)/2)).val+1=Nat.clog 2 n ∧ _;rw [rr.1,←eq]
      refine ⟨rfl,?_⟩
      change (count w k ((n+1)/2)).cost+10*(w+2)≤(k+1+1)*(10*(w+2))
      simpa only [Nat.succ_mul (k+1)] using Nat.add_le_add_right rr.2 (10*(w+2))

theorem height_inv (q : ℚ) : height q⁻¹=height q := by
  by_cases z:q=0
  · simp [z]
  · have n:=Rat.num_ne_zero.mpr z
    simp only [height,Rat.den_inv_of_ne_zero z,Rat.num_inv,Int.natAbs_mul,Int.natAbs_sign_of_ne_zero n,
      Int.natAbs_natCast,one_mul,max_comm q.den]

def run (q : ℚ) : Meter ℕ :=
  let w:=width q
  let x:=count w w (height q)
  ⟨x.val,x.cost+10*(w+2)⟩

theorem implements (q : ℚ) : (run q).val=inverseLog.val q ∧ (run q).cost ≤ inverseLog.cost q := by
  let w:=width q
  have h:Nat.clog 2 (height q) ≤ w := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (ratBound q)
  obtain ⟨a,b⟩:=count_spec w w (height q) h
  constructor
  · change (count w w (height q)).val=Nat.clog 2 (height q⁻¹)
    rw [a,height_inv]
  · change (count w w (height q)).cost+10*(w+2)≤arithP.atN w
    rw [arithP_at]
    have big : (w+2)^2 ≤ (w+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have lo : (w+2)^2≤100000*((w+2)^4) := big.trans (Nat.le_mul_of_pos_left _ (by decide))
    nlinarith only [b,lo,big,Nat.zero_le w,Nat.zero_le ((w+2)^4)]

end MostLikelyDelaunay.ParamLogBits
