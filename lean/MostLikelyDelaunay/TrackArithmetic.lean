-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BinaryMul

namespace MostLikelyDelaunay.TrackArithmetic
open LayoutCode BinaryOps

abbrev S := N×N
def readS (s : S) : ℚ := (s.1.n:ℚ) - s.2.n

variable {α : Type} [Rep α]

def ofN (a : Op α N) : Op α S := a.pair (konst (N.mk 0))
def neg (a : Op α S) : Op α S := a.R.pair a.L
private def addN (a b : Op α N) := (a.pair b).comp plus
private def mulN (a b : Op α N) := (a.pair b).comp BinaryMul.product
def add (a b : Op α S) : Op α S := (addN a.L b.L).pair (addN a.R b.R)
def sub (a b : Op α S) := add a (neg b)
def mul (a b : Op α S) : Op α S :=
  (addN (mulN a.L b.L) (mulN a.R b.R)).pair (addN (mulN a.L b.R) (mulN a.R b.L))
def leS (a b : Op α S) : Op α Bool := ((addN a.L b.R).pair (addN b.L a.R)).comp leOp
def less (a b : Op α S) := branch (leS b a) (konst false) (konst true)
def equal (a b : Op α S) := branch (leS b a) (leS a b) (konst false)

@[simp] theorem ofN_val (a : Op α N) (z : α) : readS ((ofN a).val z)=((a.val z).n:ℚ) := by
  change ((a.val z).n:ℚ) - 0 = _
  exact sub_zero _
@[simp] theorem neg_val (a : Op α S) (z : α) : readS ((neg a).val z)= -readS (a.val z) := by
  change ((a.val z).2.n:ℚ)-(a.val z).1.n = -(((a.val z).1.n:ℚ)-(a.val z).2.n)
  ring
@[simp] theorem add_val (a b : Op α S) (z : α) :
    readS ((add a b).val z)=readS (a.val z)+readS (b.val z) := by
  simp only [readS,add,addN,Op.pair,Op.comp,plus,fst,snd,Nat.cast_add]
  ring
@[simp] theorem sub_val (a b : Op α S) (z : α) :
    readS ((sub a b).val z)=readS (a.val z)-readS (b.val z) := by simp [sub,sub_eq_add_neg]
@[simp] theorem mul_val (a b : Op α S) (z : α) :
    readS ((mul a b).val z)=readS (a.val z)*readS (b.val z) := by
  simp only [readS,mul,mulN,addN,Op.pair,Op.comp,BinaryMul.product,plus,fst,snd,
    Nat.cast_add,Nat.cast_mul]
  ring
@[simp] theorem le_val (a b : Op α S) (z : α) :
    (leS a b).val z=decide (readS (a.val z)≤readS (b.val z)) := by
  change decide ((a.val z).1.n+(b.val z).2.n≤(b.val z).1.n+(a.val z).2.n)=_
  congr 1
  apply propext
  rw [←Nat.cast_le (α:=ℚ)]
  simp only [Nat.cast_add,readS]
  constructor <;> intro h <;> linarith
@[simp] theorem less_val (a b : Op α S) (z : α) :
    (less a b).val z=decide (readS (a.val z)<readS (b.val z)) := by
  by_cases h : readS (b.val z)≤readS (a.val z)
  · simp [less,branch,konst,h,not_lt_of_ge h]
  · simp [less,branch,konst,h,lt_of_not_ge h]
@[simp] theorem equal_val (a b : Op α S) (z : α) :
    (equal a b).val z=decide (readS (a.val z)=readS (b.val z)) := by
  simp only [equal,branch,le_val,konst,decide_eq_true_eq]
  split <;> rename_i h
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun k=>le_antisymm k h,fun e=>e.le⟩
  · simp [ne_of_lt (lt_of_not_ge h)]

end MostLikelyDelaunay.TrackArithmetic
