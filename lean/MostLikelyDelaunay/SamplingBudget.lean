-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.SiteWidth
import MostLikelyDelaunay.RationalMachine
import MostLikelyDelaunay.SiteRadius
import MostLikelyDelaunay.BudgetBounds

namespace MostLikelyDelaunay.SamplingBudget
open LayoutCode LayoutLists BinaryOps SampleSize
namespace Q
export RationalMachine (add mul divQ)
end Q

def natRat : Op ℕ ℚ :=
  (((MarkAxis.binary.pair (konst (N.mk 0))).pair (konst (N.mk 1)))).comp RationalMachine.asRat

@[simp] theorem natRat_val (n : ℕ) : natRat.val n=(n:ℚ) := by
  change ((n:ℚ)-(0:ℕ))/(1:ℕ)=_
  simp

def ceiling : Op ℚ N := RationalMachine.physical.comp SiteRadius.ceiling
theorem ceiling_val (x : ℚ) (h : 0≤x) : (ceiling.val x).n=⌈x⌉₊ := by
  rw [show (ceiling.val x).n = (SiteRadius.ceiling.val (SiteRead.fraction x)).n from rfl,
    SiteRadius.ceiling_value _ (SiteRead.reads x).1,(SiteRead.reads x).2,abs_of_nonneg h]

def clog : Op N ℕ :=
  ((var.pair (konst (N.mk 1))).comp BinaryDivision.difference).comp SiteWidth.digits

theorem clog_val (a : N) : clog.val a=Nat.clog 2 a.n := by
  change SiteWidth.digits.val (N.mk (a.n-1))=_
  rw [SiteWidth.digits_val]
  apply eq_of_forall_ge_iff
  intro b
  rw [Nat.size_le,Nat.clog_le_iff_le_pow (by decide : 1<2)]
  change a.n-1<2^b ↔ a.n≤2^b
  have h:=Nat.two_pow_pos b
  omega

def index : Op (ℕ×ℚ) ℕ :=
  let n := fst.comp natRat
  let sq := Q.mul n n
  (Q.divQ (Q.mul (konst 4) (Q.mul sq sq)) snd).comp (ceiling.comp clog)

theorem index_val (n : ℕ) {ε : ℚ} (he : 0<ε) : index.val (n,ε)=indexBits n ε := by
  change clog.val (ceiling.val (4*((natRat.val n*natRat.val n)*(natRat.val n*natRat.val n))/ε))=_
  simp only [natRat_val,clog_val]
  rw [show ((n:ℚ)*n)*(n*n)=(n:ℚ)^4 by ring,ceiling_val _ (by positivity)]
  rfl

def drawBin : Op (ℚ×ℚ) N :=
  let a:=(Q.divQ (konst 32) (Q.mul fst fst)).comp ceiling
  let b:=(Q.divQ (konst 2) snd).comp (ceiling.comp (clog.comp MarkAxis.binary))
  (a.pair b).comp BinaryMul.product

theorem draw_val {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) : (drawBin.val (ε,δ)).n=draws ε δ := by
  change (ceiling.val (32/(ε*ε))).n*clog.val (ceiling.val (2/δ))=_
  rw [clog_val,ceiling_val _ (by positivity),ceiling_val _ (by positivity),←sq]
  rfl

def budget : Op (ℕ×ℚ×ℚ) N :=
  let count:=snd.comp drawBin
  let k:=((fst.pair snd.L).comp index).comp MarkAxis.binary
  let m:=(fst.add fst).comp MarkAxis.binary
  (count.pair ((m.pair k).comp BinaryMul.product)).comp BinaryMul.product

def bits (n : ℕ) (ε δ : ℚ) := draws ε δ*((n+n)*indexBits n ε)
theorem budget_val (n : ℕ) {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) :
    (budget.val (n,ε,δ)).n=bits n ε δ := by
  change (drawBin.val (ε,δ)).n*((n+n)*index.val (n,ε))=_
  rw [draw_val he hd,index_val n he];rfl

private def below : Op (N×ℕ) (List ℕ) :=
  branch ((fst.pair (snd.comp MarkAxis.binary)).comp leOp) (konst []) (konst [0])

def bounded : Op (N×ℕ) ℕ :=
  ((fst.pair (snd.comp LayoutFrameTools.range)).comp below.flatE).comp length

theorem bounded_val (a : N) (h : ℕ) : bounded.val (a,h)=min h a.n := by
  change ((List.range h).flatMap (fun i => if decide (a.n ≤ i) then ([] : List ℕ) else [0])).length = min h a.n
  induction h with
  | zero=>simp
  | succ h ih=>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    by_cases p:a.n≤h <;> simp [p] <;> omega

end MostLikelyDelaunay.SamplingBudget
