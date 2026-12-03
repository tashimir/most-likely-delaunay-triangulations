-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.MarkDisk
import MostLikelyDelaunay.MarkKeys

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace MostLikelyDelaunay.MarkCatalogue
open LayoutCode LayoutLists SiteFractions CellFresh
open CellPredicates MarkCircle MarkDisk

attribute [local irreducible] MarkCircle.circleData CellPredicates.zero MarkDisk.qualifies

private def one : Op Quad (List CircleWire) :=
  choose (zero (area .first .second .third)) (konst []) (circleData.comp CandidateLists.single)

private def emitThird : Op (((XY×XY)×XY)) (List CircleWire) :=
  (fst.L.pair (fst.R.pair (snd.pair snd))).comp one

private def emitPair : Op ((List XY×XY)×XY) (List CircleWire) :=
  ((fst.R.pair snd).pair fst.L).comp emitThird.flatE

private def emitFirst : Op (List XY×XY) (List CircleWire) := (var.pair fst).comp emitPair.flatE

def triples : Op (List XY) (List CircleWire) := (var.pair var).comp emitFirst.flatE

private def trip (xs : List XY) := xs.flatMap fun a=>xs.flatMap fun b=>xs.flatMap fun c=>one.val (a,b,c,c)

private theorem triple_good (a b c : XY) (ha : good a) (hb : good b) (hc : good c) :
    (∀ z∈one.val (a,b,c,c),valid z) ∧ (one.val (a,b,c,c)).map read=
      if GridCurves.orient (xy a) (xy b) (xy c)=0 then [] else [FaceCatalogue.circle (xy a) (xy b) (xy c)] := by
  let q : Quad := (a,b,c,c)
  have h : Valid q:=⟨ha,hb,hc,hc⟩
  obtain ⟨gc,gr,eq⟩:=circle_val q h
  have ar:=area_zero .first .second .third q h
  change (zero (area .first .second .third)).val (a,b,c,c)=decide (GridCurves.orient (xy a) (xy b) (xy c)=0) at ar
  simp only [one,choose,konst,Op.comp,CandidateLists.single,cons,var,id_eq,Op.pair,ar,decide_eq_true_eq]
  split
  · simp
  · simpa only [List.mem_singleton,forall_eq,List.map_cons,List.map_nil,List.cons.injEq,and_true] using
      (show valid (circleData.val q) ∧ read (circleData.val q)=_ from ⟨⟨gc,gr⟩,eq⟩)

private theorem thirdRow (a b : XY) (ha : good a) (hb : good b) (ls : List XY) (ok : ∀ x∈ls,good x) :
    ls.flatMap (fun c=>(one.val (a,b,c,c)).map read)=
      ((ls.map xy).filter fun c=>decide (GridCurves.orient (xy a) (xy b) c≠0)).map (FaceCatalogue.circle (xy a) (xy b)) := by
  induction ls with
  | nil=>rfl
  | cons c cs ih=>
    rw [List.flatMap_cons,(triple_good a b c ha hb (ok c (.head _))).2,ih (fun x h=>ok x (.tail _ h))]
    by_cases h:GridCurves.orient (xy a) (xy b) (xy c)=0 <;> simp [h]

theorem generated (xs : List XY) (ok : ∀ x∈xs,good x) :
    (∀ d∈triples.val xs,valid d) ∧ (triples.val xs).map read =
      (xs.map xy).flatMap (fun a=>(xs.map xy).flatMap fun b=>
        ((xs.map xy).filter fun c=>decide (GridCurves.orient a b c≠0)).map (FaceCatalogue.circle a b)) := by
  simp only [triples,emitFirst,emitPair,emitThird,Op.comp,Op.pair,Op.flatE,Op.L,Op.R,fst,snd,var,id_eq]
  change (∀ d∈trip xs,valid d) ∧ (trip xs).map read=_
  constructor
  · intro d h
    obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
    obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h
    obtain ⟨c,hc,h⟩:=List.mem_flatMap.mp h
    exact (triple_good a b c (ok a ha) (ok b hb) (ok c hc)).1 d h
  · unfold trip
    simp only [List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro a ha;apply List.flatMap_congr;intro b hb
    exact thirdRow a b (ok a ha) (ok b hb) xs ok

private def sameCircle : Op (CircleWire×CircleWire) Bool :=
  andOp ((fst.L.pair snd.L).comp same) (eqF native fst.R snd.R)

private def keys : MarkKeys.Key CircleWire FaceCatalogue.Circle where
  fallback:=((whole 0 0,whole 0 0),whole 0 0)
  value:=read
  valid:=valid
  cmp:=sameCircle
  law:=by
    intro u v hu hv
    rw [sameCircle,andOp_iff]
    change same.val (u.1,v.1)=true ∧ (eqF native fst.R snd.R).val (u,v)=true ↔ _
    rw [same_iff hu.1 hv.1,eq_val _ _ _ _ hu.2 hv.2,decide_eq_true_eq]
    exact ⟨fun ⟨a,b⟩ => Prod.ext a b, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

def disks : Op (List XY×List XY) (List CircleWire) :=
  let us:=fst.comp (triples.comp (MarkKeys.distinct keys))
  let test:= (fst.L.pair (fst.R.pair snd)).comp qualifies
  (var.pair us).comp (choose test (snd.comp CandidateLists.single) (konst [])).flatE

theorem catalogue_val (ps cs : List XY) (hp : ∀ p∈ps,good p) (hc : ∀ p∈cs,good p) :
    (∀ d∈disks.val (ps,cs),valid d) ∧ (disks.val (ps,cs)).map read=FaceCatalogue.catalogue (ps.map xy) (cs.map xy) := by
  have ⟨us,e⟩:=generated ps hp
  let uniq:=(MarkKeys.distinct keys).val (triples.val ps)
  have validU : ∀ x∈uniq,valid x:=MarkKeys.proper_out keys _ us
  have uniqEq : uniq.map read=((triples.val ps).map read).dedup:=MarkKeys.read keys _ us
  simp only [disks,Op.comp,Op.pair,Op.L,Op.R,fst,snd,var,id_eq,Op.flatE,choose,CandidateLists.single,cons,konst]
  change (∀ d∈uniq.flatMap (fun x=>if qualifies.val (ps,cs,x) then [x] else []),valid d) ∧
    (uniq.flatMap (fun x=>if qualifies.val (ps,cs,x) then [x] else [])).map read=_
  constructor
  · intro d mem;obtain ⟨x,hx,h⟩:=List.mem_flatMap.mp mem
    split at h
    · exact (List.mem_singleton.mp h) ▸ validU _ hx
    · cases h
  · change _=(((ps.map xy).flatMap (fun a=>(ps.map xy).flatMap fun b=>
        ((ps.map xy).filter fun c=>decide (GridCurves.orient a b c≠0)).map (FaceCatalogue.circle a b)))).dedup.filter _
    rw [←e,←uniqEq]
    have filt (ls : List CircleWire) (ok : ∀ x∈ls,valid x) :
        (ls.flatMap (fun x=>if qualifies.val (ps,cs,x) then [x] else [])).map read =
        (ls.map read).filter (fun x=>decide (FaceCatalogue.qualifies (ps.map xy).toFinset (cs.map xy).toFinset x)) := by
      induction ls with
      | nil=>rfl
      | cons x xs ih=>
        have eq:=qualifies_val ps cs x hp hc (ok x (.head _))
        simp only [List.flatMap_cons,List.map_append,List.map_cons]
        rw [ih (fun p h=>ok p (.tail _ h))]
        by_cases h:qualifies.val (ps,cs,x)=true
        · simp [h,eq.mp h]
        · simp [h,show ¬FaceCatalogue.qualifies (ps.map xy).toFinset (cs.map xy).toFinset (read x)
            from fun v=>h (eq.mpr v)]
    exact filt uniq validU

end MostLikelyDelaunay.MarkCatalogue
