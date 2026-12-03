-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.BitArithmetic
import MostLikelyDelaunay.FaceCostRational

namespace MostLikelyDelaunay.BitArithmeticFace

open BitArithmeticWords BitArithmetic FaceCost FaceCost.Code RationalClearance

private theorem height_at {x : ℚ} {B : ℕ} (h : width x≤B) : height x≤2^B :=
  (ratBound x).trans (Nat.pow_le_pow_right (by decide) h)

private theorem inputs (x y : ℚ) :
    height x≤2^(width (x,y)) ∧ height y≤2^(width (x,y)) := by
  change height x≤2^(width x+width y+1) ∧ height y≤2^(width x+width y+1)
  exact ⟨height_at (by omega),height_at (by omega)⟩

def arithmeticCode : Op → Code (ℚ × ℚ) ℚ
  | .add => addOp
  | .sub => subOp
  | .mul => mulOp
  | .div => divOp

theorem arithmetic_implements (op : Op) (x y : ℚ) :
    let r := run op (width (x,y)) x y
    r.val=BitArithmetic.repr ((arithmeticCode op).val (x,y)) ∧ r.cost≤(arithmeticCode op).cost (x,y) := by
  have h := run_exact op _ x y (inputs x y).1 (inputs x y).2
  have c := run_cost op (width (x,y)) x y
  have p : arithP.atN (width (x,y))=opBudget (width (x,y)) := arithP_at _
  have le : (run op (width (x,y)) x y).cost≤arithP.atN (width (x,y)) := by omega
  cases op <;> exact ⟨h,le⟩

inductive Test where | lt | le | eq

private def signTest : Test → ℤ → Bool
  | .lt,z => decide (z<0)
  | .le,z => decide (z≤0)
  | .eq,z => decide (z=0)

def relation : Test → ℚ → ℚ → Bool
  | .lt,x,y => decide (x<y)
  | .le,x,y => decide (x≤y)
  | .eq,x,y => decide (x=y)

def compareBits (test : Test) (x y : ℚ) : Meter Bool :=
  let B := width (x,y)
  let r := run .sub B x y
  ⟨signTest test r.val.1,r.cost+4*workWidth B+6⟩

private theorem signTest_exact (test : Test) (x y : ℚ) :
    signTest test (x-y).num=relation test x y := by
  cases test with
  | lt =>
    have h : (x-y).num<0 ↔ x<y := by rw [←not_le,Rat.num_nonneg,not_le,sub_neg]
    simp only [signTest,relation,h]
  | le =>
    have h : (x-y).num≤0 ↔ x≤y := by
      rw [←Int.neg_nonneg,←Rat.neg_num,Rat.num_nonneg,neg_nonneg,sub_nonpos]
    simp only [signTest,relation,h]
  | eq => simp [signTest,relation,sub_eq_zero]

theorem comparison_implements (test : Test) (x y : ℚ) :
    (compareBits test x y).val=(compareOp (relation test)).val (x,y) ∧
    (compareBits test x y).cost≤(compareOp (relation test)).cost (x,y) := by
  constructor
  · simp only [compareBits,run_exact _ _ _ _ (inputs x y).1 (inputs x y).2]
    exact signTest_exact test x y
  · change (run .sub (width (x,y)) x y).cost+4*workWidth _+6 ≤ arithP.atN _
    rw [arithP_at]
    have := run_cost .sub (width (x,y)) x y
    unfold opBudget at this
    omega

def minBits (x y : ℚ) : Meter (ℤ × ℕ) :=
  let c := compareBits .le x y
  ⟨if c.val then BitArithmetic.repr x else BitArithmetic.repr y,c.cost+4*workWidth (width (x,y))+14⟩

theorem min_implements (x y : ℚ) :
    (minBits x y).val=BitArithmetic.repr (minOp.val (x,y)) ∧ (minBits x y).cost≤minOp.cost (x,y) := by
  constructor
  · rw [minBits,(comparison_implements .le x y).1]
    change (if decide (x≤y)=true then BitArithmetic.repr x else BitArithmetic.repr y)=BitArithmetic.repr (min x y)
    by_cases h : x≤y
    · simp [h]
    · simp [h,min_eq_right (le_of_not_ge h)]
  · change (run .sub (width (x,y)) x y).cost+4*workWidth _+6+4*workWidth _+14 ≤ arithP.atN _
    rw [arithP_at]
    have := run_cost .sub (width (x,y)) x y
    unfold opBudget at this
    omega

def absBits (x : ℚ) : Meter (ℤ × ℕ) := ⟨((x.num.natAbs:ℤ),x.den),4*width x+4⟩

theorem abs_implements (x : ℚ) :
    (absBits x).val=BitArithmetic.repr (absOp.val x) ∧ (absBits x).cost≤absOp.cost x := by
  constructor
  · change ((x.num.natAbs:ℤ),x.den)=((|x|).num,(|x|).den)
    rcases le_total 0 x with h|h
    · simp [abs_of_nonneg h,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)]
    · have hn : x.num≤0 := by rw [←Int.neg_nonneg,←Rat.neg_num,Rat.num_nonneg,neg_nonneg]; exact h
      simp [abs_of_nonpos h,Int.ofNat_natAbs_of_nonpos hn]
  · change 4*width x+4 ≤ arithP.atN (width x)
    rw [arithP_at]
    nlinarith only [Nat.zero_le (width x),Nat.zero_le (width x*width x),
      Nat.zero_le (width x*width x*width x),Nat.zero_le (width x*width x*width x*width x)]

end MostLikelyDelaunay.BitArithmeticFace
