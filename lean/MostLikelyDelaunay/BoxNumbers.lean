-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.RationalMachine
import MostLikelyDelaunay.SiteRadius
import MostLikelyDelaunay.MarkDistinct
import MostLikelyDelaunay.BoxLists
import MostLikelyDelaunay.FaceCostBox

namespace MostLikelyDelaunay.BoxNumbers
open GridCurves WordMachine LayoutCode LayoutLists BinaryOps SiteFractions
open RationalMachine
open SiteRead (fraction reads)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open BoxLists (mapWith findWith optionC constC)

def pointOut : Op XY Point := (fst.comp asRat).pair (snd.comp asRat)
def pointIn : Op Point XY := (fst.comp physical).pair (snd.comp physical)

theorem interpreted (p : Point) : good (pointIn.val p) ∧ xy (pointIn.val p)=p :=
  ⟨⟨(reads _).1,(reads _).1⟩,Prod.ext (reads _).2 (reads _).2⟩

def selector : Op (List Point×Point×ℚ) Point :=
  let data := ((fst.comp (OpMap pointIn)).pair ((snd.L.comp pointIn).pair (snd.R.comp physical)))
  let machine:=data.comp (MarkDistinct.select.comp pointOut)
  ⟨FaceCost.selectC.val,machine.tm,fun ⟨ps,p,r⟩=>by
    rw [machine.run,FaceCost.selectC_val]
    have ok (z) (h:z∈ps.map pointIn.val) : good z:=by
      obtain ⟨v,_,rfl⟩:=List.mem_map.mp h;exact (interpreted v).1
    have eq:= (MarkDistinct.selector (ps.map pointIn.val) (pointIn.val p) (fraction r)
      (interpreted p).1 (reads r).1 ok).2
    change enc (xy (MarkDistinct.select.val (ps.map pointIn.val,pointIn.val p,fraction r)))=_
    apply congrArg enc
    rw [eq,(interpreted p).2,(reads r).2]
    have list : (ps.map pointIn.val).map xy=ps:=by
      clear eq ok
      induction ps with
      | nil=>rfl
      | cons a xs ih=>exact congrArg₂ List.cons (interpreted a).2 ih
    rw [list]⟩

private def sizeQ : Op ℚ N :=
  let n:=physical.L.comp plus
  branch ((n.pair physical.R).comp leOp) physical.R n

private theorem size_val (q : ℚ) : (sizeQ.val q).n=RationalClearance.height q := by
  have mag : (physical.val q).1.1.n+(physical.val q).1.2.n=q.num.natAbs := by
    change (fraction q).1.1.n+(fraction q).1.2.n=_
    unfold fraction;split <;> simp
  change (if decide ((physical.val q).1.1.n+(physical.val q).1.2.n≤q.den) then N.mk q.den else N.mk ((physical.val q).1.1.n+(physical.val q).1.2.n)).n=_
  rw [mag]; by_cases h:q.num.natAbs≤q.den <;> simp [h,RationalClearance.height,max_def]

private def toRat : Op N ℚ :=
  lift ((var.pair (konst (N.mk 0))).pair (konst (N.mk 1))) (fun z=>(z.n:ℚ))
    (by intro z;exact ⟨Nat.one_ne_zero,by change ((z.n:ℚ)-0)/1=_;simp⟩)
private def high : Op (List ℚ) N :=
  (((OpMap sizeQ).pair (konst [N.mk 1])).comp app).comp SiteRadius.maximum
private theorem high_val (xs : List ℚ) : (high.val xs).n=RationalClearance.maxHeight xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change max (sizeQ.val a).n (high.val xs).n=max (RationalClearance.height a) (RationalClearance.maxHeight xs)
    rw [size_val,ih]
def maxHeightC : Op (List ℚ) ℚ :=
  ⟨fun xs=>(RationalClearance.maxHeight xs:ℚ),(high.comp toRat).tm,fun xs=>by
    rw [(high.comp toRat).run];exact congrArg enc (congrArg (fun n : ℕ=>(n:ℚ)) (high_val xs))⟩

private def smallest (xs : List ℚ) :=
  xs.find? (fun q=>decide (∀ z∈xs, q≤z))

private def minimumFind : Op (List ℚ) (Option ℚ) :=
  let all:=CellFresh.allOn fst (leQ fst.R snd)
  findWith var all

private theorem minimum_value (xs : List ℚ) : minimumFind.val xs=smallest xs := by
  rw [show minimumFind.val xs=xs.find? (fun b=>
    (CellFresh.allOn fst (leQ fst.R snd)).val (xs,b)) from FaceCost.Code.tagged_find ..]
  unfold smallest
  congr 1
  funext q;apply Bool.eq_iff_iff.mpr
  rw [CellFresh.allOn_iff,decide_eq_true_eq]
  simp only [fst,leQ,Op.comp,snd,decide_eq_true_eq]

private theorem exists_min (xs : List ℚ) : smallest (1::xs)=some (FaceCost.minList xs) := by
  let s:=1::xs
  have mem:=FaceCost.minList_mem xs
  have lower:=@FaceCost.minList_le xs
  cases e:smallest (1::xs) with
  | none=>
    have k:=List.find?_eq_none.mp e (FaceCost.minList xs) mem
    exact False.elim (k (decide_eq_true (fun z hz=>lower hz)))
  | some q=>
    have prop:=List.find?_some (show s.find? (fun q=>decide (∀ z∈s,q≤z))=some q from e)
    have hq:=List.mem_of_find?_eq_some e
    have eq:q=FaceCost.minList xs:=le_antisymm ((of_decide_eq_true prop) _ mem) (lower hq)
    rw [eq]

def minListC : Op (List ℚ) ℚ :=
  let c:=((konst (1:ℚ)).pair var).comp cons |>.comp minimumFind |>.comp
    (optionC var (constC 1) snd)
  ⟨FaceCost.minList,c.tm,fun xs=>by
    rw [c.run]
    dsimp only [c,Op.comp,Op.pair,konst,var,cons,optionC,constC,snd]
    rw [minimum_value,exists_min]
    rfl⟩

end MostLikelyDelaunay.BoxNumbers
