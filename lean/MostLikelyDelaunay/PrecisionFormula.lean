-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.NumericFinish

namespace MostLikelyDelaunay.PrecisionFormula
open SingleSchedule ScheduleParams ParamBinary ParamArithmetic
open FaceCost RationalClearance
open scoped ParamArithmetic

theorem clog_double (x : ℕ) (hx : 0<x) :
    Nat.clog 2 (x*2)=Nat.clog 2 x+1 := by
  apply Nat.le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1<2) x)
  · obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show Nat.clog 2 (x*2)≠0 by
      intro h
      have le:=Nat.le_pow_clog (by decide : 1<2) (x*2)
      rw [h,pow_zero] at le;omega)
    rw [hj,Nat.succ_le_succ_iff,Nat.clog_le_iff_le_pow (by decide : 1<2)]
    have le:=Nat.le_pow_clog (by decide : 1<2) (x*2)
    rw [hj,pow_succ] at le;omega

theorem shift (x e : ℕ) (hx : 0<x) :
    Nat.clog 2 (x*2^e)=Nat.clog 2 x+e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,←Nat.mul_assoc,clog_double _ (by positivity),ih,Nat.add_assoc]

theorem inverse_tolerance (F : Constants) (m M n B b H : ℕ) :
    ((tau F).val (m,M,n,B,b,H))⁻¹ =
    (((16*F.density*M)*2^(M+H) : ℕ) : ℚ) := by
  change (((rationalPower (1/2)).val H)/(16*(F.density:ℚ)*(M:ℚ)*(rationalPower 2).val M))⁻¹=_
  rw [rationalPower_val,rationalPower_val]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, pow_add]
  ring_nf
  norm_num
  ring

theorem exact_log (F : Constants) (m M n B b H : ℕ) :
    inverseLog.val ((tau F).val (m,M,n,B,b,H)) =
    if 16*F.density*M=0 then 0 else Nat.clog 2 (16*F.density*M)+M+H := by
  change Nat.clog 2 (height ((tau F).val (m,M,n,B,b,H))⁻¹)=_
  rw [inverse_tolerance]
  simp only [height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  split
  · rename_i h
    rw [h,zero_mul];rfl
  · rename_i h
    have hp : 0<(16*F.density*M)*2^(M+H) := Nat.mul_pos (by omega) (by positivity)
    rw [max_eq_left hp,shift _ _ (by omega),Nat.add_assoc]

end MostLikelyDelaunay.PrecisionFormula
