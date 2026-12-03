-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.CanonicalFraction
import MostLikelyDelaunay.DigitList
import MostLikelyDelaunay.ParamLogBits
import MostLikelyDelaunay.LayoutLists
import MostLikelyDelaunay.LayoutFrameTools

namespace MostLikelyDelaunay.SiteWidth
open LayoutCode LayoutLists BinaryOps SiteFractions
open RationalClearance FaceCost

def nmax : Op (N×N) N := branch leOp snd fst
theorem nmax_val (a b : N) : (nmax.val (a,b)).n=max a.n b.n := by
  by_cases h:a.n≤b.n
  · change (if decide (a.n≤b.n) then b else a).n=_;simp [h]
  · change (if decide (a.n≤b.n) then b else a).n=_;simp [h,max_eq_left (by omega : b.n≤a.n)]

def heightOp : Op Frac N := CanonicalFraction.parts.R.comp nmax
theorem height_val (p : Frac) (h:proper p) : (heightOp.val p).n=height (val p) := by
  change (nmax.val (CanonicalFraction.parts.val p).2).n=_
  rw [CanonicalFraction.reduced p h,nmax_val]
  rfl

def digits : Op N ℕ := DigitList.unpack.comp length
theorem digits_val (n : N) : digits.val n=n.n.size := (Nat.size_eq_bits_len n.n)

def fieldWidth : Op Frac ℕ := heightOp.comp digits
theorem field_val (p : Frac) (h:proper p) : fieldWidth.val p=width (val p) := by
  change digits.val (heightOp.val p)=_
  rw [digits_val,height_val p h]
  let v:=height (val p)
  have pv : v≠0 := Nat.ne_of_gt ((val p).den_pos.trans_le (Nat.le_max_right _ _))
  have a:=Nat.lt_size.mpr (Nat.log2_self_le pv)
  have b:v.size≤v.log2+1:=Nat.size_le.mpr Nat.lt_log2_self
  change v.size=v.log2+1
  omega

def invlog : Op Frac ℕ :=
  ((heightOp.pair (konst (N.mk 1))).comp BinaryDivision.difference).comp digits

theorem logarithm (p : Frac) (h:proper p) : invlog.val p=Nat.clog 2 (height (val p)⁻¹) := by
  rw [ParamLogBits.height_inv]
  change digits.val (N.mk ((heightOp.val p).n-1))=_
  rw [digits_val,height_val p h]
  obtain ⟨k,e⟩:=Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt ((val p).den_pos.trans_le (Nat.le_max_right _ _)) : height (val p)≠0)
  rw [e];change k.size=Nat.clog 2 (k+1)
  apply le_antisymm
  · apply Nat.size_le.mpr
    have h:=Nat.le_pow_clog (by decide : 1<2) (k+1);omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
    have h:=Nat.size_le.mp (show k.size≤k.size by rfl);omega

private def pointTicks : Op XY ℕ := ((fst.comp fieldWidth).add (snd.comp fieldWidth)).add (konst 2)
def listWidth : Op (List XY) ℕ :=
  let each:=(snd.comp pointTicks).comp LayoutFrameTools.range
  (((konst (0:ℕ)).pair var).comp each.flatE).comp length |>.add (konst 1)

theorem measured (xs : List XY) (ok : ∀ p∈xs,good p) : listWidth.val xs=width (xs.map xy) := by
  change (xs.flatMap (fun p=>List.range (pointTicks.val p))).length+1=_
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have hp:=ok a (by simp)
    have rest:=ih (fun p h=>ok p (by simp [h]))
    rw [List.flatMap_cons,List.length_append,List.length_range]
    change (fieldWidth.val a.1+fieldWidth.val a.2+2)+_+1=width (val a.1)+width (val a.2)+1+1+width (xs.map xy)
    rw [field_val _ hp.1,field_val _ hp.2]
    omega

end MostLikelyDelaunay.SiteWidth
