-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.MarkCircle
import MostLikelyDelaunay.MarkDistinct
import MostLikelyDelaunay.MarkExtrema

namespace MostLikelyDelaunay.MarkDisk
open LayoutCode LayoutLists SiteFractions CellFresh
open MarkCircle MarkExtrema

abbrev CircleWire := XY × Frac
abbrev Context := List XY × List XY × CircleWire
def read (d : CircleWire) : FaceCatalogue.Circle := (xy d.1,val d.2)
def valid (d : CircleWire) := good d.1 ∧ proper d.2

private abbrev Test := CircleWire × XY
private def distance : Op Test Frac := (fst.L.pair snd).comp squared
def onDisk : Op Test Bool := eqF native distance fst.R
def outside : Op Test Bool := (fst.R.pair distance).comp leF

theorem tests (d : CircleWire) (x : XY) (hd : valid d) (hx : good x) :
    (onDisk.val (d,x)=true ↔ RationalClearance.distSq (xy d.1) (xy x)=val d.2) ∧
    (outside.val (d,x)=true ↔ val d.2≤RationalClearance.distSq (xy d.1) (xy x)) := by
  obtain ⟨ok,e⟩:=squared_val d.1 x hd.1 hx
  have v : val (distance.val (d,x))=RationalClearance.distSq (xy d.1) (xy x):=e
  have p : proper (distance.val (d,x)):=ok
  constructor
  · rw [onDisk,eq_val _ _ _ _ p hd.2,v,decide_eq_true_eq];rfl
  · change leF.val (d.2,distance.val (d,x))=true ↔ _
    rw [leF_val _ _ hd.2 p,v,decide_eq_true_eq]

def vertices : Op (CircleWire × List XY) (List XY) :=
  (choose onDisk (snd.comp CandidateLists.single) (konst [])).flatE

theorem vertices_val (d : CircleWire) (xs : List XY) (hd : valid d) (hs:∀ x∈xs,good x) :
    (vertices.val (d,xs)).map xy=(xs.map xy).filter (fun p=>decide (RationalClearance.distSq (xy d.1) p=val d.2)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change ((if onDisk.val (d,x) then [x] else []) ++ vertices.val (d,xs)).map xy=_
    rw [List.map_append,ih (fun x hx=>hs x (.tail _ hx))]
    have e:=(tests d x hd (hs x (.head _))).1
    by_cases h : onDisk.val (d,x)=true
    · simp [h,(e.mp h)]
    · simp [h,show ¬RationalClearance.distSq (xy d.1) (xy x)=val d.2 from fun s=>h (e.mpr s)]

private def unprotected : Op (List XY × CircleWire) Bool :=
  let off:=allOn (fst : Op (List XY × CircleWire) (List XY)) (notOp ((fst.R.L.pair snd).comp same))
  choose (eqF native snd.R (konst (whole 1 0))) off (konst true)

private theorem notProtected (cs : List XY) (d : CircleWire) (ok : ∀ c∈cs,good c) (hd : valid d) :
    unprotected.val (cs,d)=true ↔ ¬(xy d.1∈(cs.map xy).toFinset ∧ val d.2=1) := by
  let off:=allOn (fst : Op (List XY × CircleWire) (List XY))
    (notOp ((fst.R.L.pair snd).comp same))
  change (if (eqF native snd.R (konst (whole 1 0))).val (cs,d) then off.val (cs,d) else true)=true ↔ _
  rw [eq_val _ _ _ _ hd.2 (whole_ok 1 0)]
  change (if decide (val d.2=val (whole 1 0)) then off.val (cs,d) else true)=true ↔ _
  simp only [whole_val,Nat.cast_one,Nat.cast_zero,sub_zero,decide_eq_true_eq,List.mem_toFinset]
  by_cases h:val d.2=1
  · simp only [h,ite_true,and_true,off,allOn_iff,notOp_iff]
    change (∀ x∈cs,¬same.val (d.1,x)=true) ↔ _
    constructor
    · rintro H mem
      obtain ⟨c,hc,e⟩:=List.mem_map.mp mem
      exact H c hc ((same_iff hd.1 (ok c hc)).2 e.symm)
    · intro H c hc e
      exact H (List.mem_map.mpr ⟨c,hc,((same_iff hd.1 (ok c hc)).1 e).symm⟩)
  · simp [h]

def qualifies : Op Context Bool :=
  let d:=snd.R
  let pts:=fst.comp MarkDistinct.distinct
  let allOut:=(d.pair fst).comp (allOn snd ((fst.L.pair snd).comp outside))
  let cardinal:=((d.pair pts).comp vertices).comp LayoutCode.length
  andOp allOut (andOp (((konst 4).pair cardinal).comp le) (snd.comp unprotected))

theorem qualifies_val (ps cs : List XY) (d : CircleWire) (hp : ∀ x∈ps,good x) (hc : ∀ c∈cs,good c) (hd : valid d) :
    qualifies.val (ps,cs,d)=true ↔ FaceCatalogue.qualifies (ps.map xy).toFinset (cs.map xy).toFinset (read d) := by
  let ds:=MarkDistinct.distinct.val ps
  let pred:=fun p=>decide (RationalClearance.distSq (xy d.1) p=val d.2)
  have eq : ds.map xy=(ps.map xy).dedup:=MarkDistinct.read ps hp
  have ed:=vertices_val d ds hd (MarkDistinct.proper_out ps hp)
  have sz := congrArg List.length ed
  have nodup : ((ds.map xy).filter pred).Nodup := (eq ▸ List.nodup_dedup _).filter _
  have setEq : ((ds.map xy).filter pred).toFinset=FaceCatalogue.onCircle (ps.map xy).toFinset (read d) := by
    ext p
    change p∈((ds.map xy).filter pred).toFinset ↔ p∈Finset.filter _ _
    rw [Finset.mem_filter]
    simp [eq,pred,read]
  have count : (vertices.val (d,ds)).length=(FaceCatalogue.onCircle (ps.map xy).toFinset (read d)).card := by
    rw [←setEq,List.toFinset_card_of_nodup nodup]
    simpa using sz
  rw [qualifies,andOp_iff,andOp_iff]
  change (allOn (snd : Op (CircleWire×List XY) (List XY)) ((fst.L.pair snd).comp outside)).val (d,ps)=true ∧
      decide (4≤(vertices.val (d,ds)).length)=true ∧ unprotected.val (cs,d)=true ↔ _
  rw [allOn_iff,count,decide_eq_true_eq,notProtected cs d hc hd]
  change (∀ x∈ps,outside.val (d,x)=true) ∧ _ ∧ _ ↔ _
  have test (x) (hx:x∈ps) := (tests d x hd (hp x hx)).2
  simp +contextual only [test,FaceCatalogue.qualifies,List.mem_toFinset,List.mem_map,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,read]
  try grind

end MostLikelyDelaunay.MarkDisk
