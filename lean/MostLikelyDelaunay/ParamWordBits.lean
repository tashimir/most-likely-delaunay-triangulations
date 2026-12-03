-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.ParamCutoff

namespace MostLikelyDelaunay.ParamWordBits
open FaceCost ParamArithmetic ParamCutoff BitArithmeticWords
open scoped ParamArithmetic

private theorem op_allowance (w : ℕ) : (30*w+10)*(w+1)+10 ≤ arithP.atN w := by
  rw [arithP_at]
  have h:=Nat.pow_le_pow_right (by omega : 0<w+2) (by decide : 2≤4)
  nlinarith only [h,Nat.zero_le w,Nat.zero_le (w^2),Nat.zero_le ((w+2)^4)]

theorem arithmetic (a b : ℕ) :
    let w:=width (a,b)
    (ripple false w a b 0).val.1=plus.val (a,b) ∧
    (ripple false w a b 0).cost≤plus.cost (a,b) ∧
    (multiply w a w b).val=product.val (a,b) ∧
    (multiply w a w b).cost≤product.cost (a,b) ∧
    (decide ((ripple true w b a 1).val.2=1))=cmp.val (a,b) ∧
    (ripple true w b a 1).cost+2≤cmp.cost (a,b) := by
  let w:=width (a,b)
  have aw:a<w := by change a<a+1+(b+1)+1;omega
  have bw:b<w := by change b<a+1+(b+1)+1;omega
  have sw:a+b<w := by change a+b<a+1+(b+1)+1;omega
  have w2:=Nat.lt_two_pow_self (n:=w)
  have p:a*b<2^w := calc
    _≤2^a*2^b := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _=2^(a+b) := (pow_add ..).symm
    _<2^w := Nat.pow_lt_pow_right (by decide) sw
  have c:=op_allowance w
  have bnd:=multiply_cost w a w b
  have ad:=ripple_cost false w a b 0
  have sub:=ripple_cost true w b a 1
  have le:24*w+4≤(30*w+10)*(w+1)+10 := by nlinarith only [Nat.zero_le (w*w),Nat.zero_le w]
  have eq:decide ((ripple true w b a 1).val.2=1)=decide (a≤b) :=
    by simp only [(compare_sub _ _ _ (bw.trans w2) (aw.trans w2)).1]
  refine ⟨add_exact w a b (sw.trans w2),?_,multiply_exact w a w b (bw.trans w2) p,?_,eq,?_⟩
  · change (ripple false w a b 0).cost≤arithP.atN w;omega
  · change (multiply w a w b).cost≤arithP.atN w
    rw [bnd];exact (by rw [Nat.mul_add];omega : (30*w+10)*w+2≤(30*w+10)*(w+1)+10) |>.trans c
  · change (ripple true w b a 1).cost+2≤arithP.atN w;omega

end MostLikelyDelaunay.ParamWordBits
