-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CellBoxes
import MostLikelyDelaunay.CellJitter

namespace MostLikelyDelaunay.CellJitterAll
open LayoutCode SiteFractions CellBoxes
open GridCurves
open CellJitter (reciprocal reciprocates radius radius_ok)

def placement : Op (Frac×List XY) (List XY) :=
  let input:=(snd.pair fst : Op (Frac×XY) Box).mapE
  ((konst []).pair input).comp (finish.comp rev)

private theorem history (s ps : List Point) (d : ℚ) :
    (FinishCost.loop FaceCost.selectC s (ps.map (fun p=>(p,d)))).reverse=
      s.reverse++GenericPlacement.place s.toFinset d ps := by
  induction ps generalizing s with
  | nil=>simp [FinishCost.loop,GenericPlacement.place]
  | cons p ps ih=>
    rw [List.map_cons,FinishCost.loop,ih,FaceCost.selectC_val]
    simp [GenericPlacement.place,List.append_assoc]

theorem placed (ps : List XY) (d : Frac) (hp : ∀ p∈ps,good p) (hd : proper d) :
    let qs:=placement.val (d,ps)
    (∀ q∈qs,good q) ∧ qs.map xy=GenericPlacement.place ∅ (val d) (ps.map xy) := by
  let bs:=ps.map fun p=>(p,d)
  have boxes : ∀ b∈bs,good b.1 ∧ proper b.2 := by
    intro b hb;obtain ⟨p,h,rfl⟩:=List.mem_map.mp hb;exact ⟨hp p h,hd⟩
  obtain ⟨ok,e⟩:=exact_finish [] bs (by simp) boxes
  change (∀ q∈(finish.val ([],bs)).reverse,good q) ∧ ((finish.val ([],bs)).reverse).map xy=_
  refine ⟨fun q h=>ok q (List.mem_reverse.mp h),?_⟩
  rw [List.map_reverse,e]
  have conv : bs.map boxValue=(ps.map xy).map (fun p=>(p,val d)) := by simp [bs,boxValue,List.map_map,Function.comp_def]
  simp only [conv,List.map_nil,history,List.toFinset_nil,List.reverse_nil,List.nil_append]

private def scaleBy : Op (Frac×XY) XY := (mulF native snd.L fst).pair (mulF native snd.R fst)

def sites : Op (List XY×Frac×Frac) (List XY) :=
  let ys:=((snd.comp radius).pair fst).comp placement
  ((snd.L.comp reciprocal).pair ys).comp scaleBy.mapE

theorem computed (ps : List XY) (s t : Frac) (hp : ∀ p∈ps,good p) (hs : proper s) (ht : proper t)
    (spos : 0<val s) :
    let ys:=sites.val (ps,s,t)
    (∀ y∈ys,good y) ∧ ys.map xy=GenericCentres.centres (val s) (val t) (ps.map xy) := by
  let r:=radius.val (s,t)
  obtain ⟨hr,er⟩:=radius_ok s t hs ht
  obtain ⟨h,eq⟩:=placed ps r hp hr
  let qs:=placement.val (r,ps)
  have hi:=reciprocates s hs spos
  let scale:=fun q:XY=>scaleBy.val (reciprocal.val s,q)
  have read (q:XY) : xy (scale q)=GenericCentres.rescale (val s) (xy q) := by
    apply Prod.ext
    all_goals change val ((mulF native _ _).val (reciprocal.val s,q))=_
              rw [mul_val]
    all_goals change _ * val (reciprocal.val s)=_ / _
              simp only [hi.2,div_eq_mul_inv,one_mul]; rfl
  change (∀ p∈qs.map scale,good p) ∧ (qs.map scale).map xy=_
  constructor
  · intro p mem;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp mem
    exact ⟨(mul_ok ..).2 ⟨(h q hq).1,hi.1⟩,(mul_ok ..).2 ⟨(h q hq).2,hi.1⟩⟩
  · rw [List.map_map]
    change qs.map (fun a=>xy (scale a))=_
    simp only [read]
    change qs.map (GenericCentres.rescale (val s) ∘ xy)=_
    rw [←List.map_map,show qs.map xy=_ from eq,show val r=_ from er]
    rfl

end MostLikelyDelaunay.CellJitterAll
