-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.MarkGuards
import MostLikelyDelaunay.MarkCatalogue
import MostLikelyDelaunay.CellBoxes
import MostLikelyDelaunay.PolygonBoxes
import MostLikelyDelaunay.CompletionOrder

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
namespace MostLikelyDelaunay.CompletionTape
open LayoutCode LayoutLists SiteFractions MarkDisk
open BoxNumbers (pointOut pointIn interpreted)
open RationalMachine (physical)
open CellBoxes (Box boxValue)

abbrev Input := List XY × List XY
abbrev Row := Input × CircleWire

attribute [local irreducible] MarkGuards.run MarkCatalogue.disks MarkDisk.vertices
  CellBoxes.finish MarkDistinct.distinct PolygonBoxes.boxCode

private def wireBox : Op (GridCurves.Point × ℚ) Box := (fst.comp pointIn).pair (snd.comp physical)
private def emit : Op Row Box :=
  let vs : Op Row (List XY) := (snd.pair fst.L).comp vertices
  let points:=OpMap pointOut
  ((fst.R.comp points).pair (vs.comp points)).comp (PolygonBoxes.boxCode.comp wireBox)

private theorem emit_val (ps cs : List XY) (d : CircleWire) (hp : ∀ x∈ps,good x) (hd : valid d) :
    let b:=emit.val ((ps,cs),d)
    (good b.1 ∧ proper b.2) ∧ boxValue b=CompletionOrder.faceBox (ps.map xy) (cs.map xy) (read d) := by
  let vs:=vertices.val (d,ps)
  let q:=PolygonBoxes.boxCode.val (cs.map xy,vs.map xy)
  have ew : emit.val ((ps,cs),d)=wireBox.val q := by
    rfl
  dsimp only
  rw [ew]
  have c:=interpreted q.1
  have r:=SiteRead.reads q.2
  refine ⟨⟨c.1,r.1⟩,?_⟩
  change (xy (pointIn.val q.1),val (physical.val q.2))=_
  rw [c.2,show val (physical.val q.2)=q.2 from r.2]
  change q=_
  unfold q
  rw [PolygonBoxes.builds]
  have ve : vs.map xy=RationalCompletion.vertices (ps.map xy) (read d):=vertices_val d ps hd hp
  rw [ve]
  rfl

attribute [local irreducible] emit

private def boxes : Op Input (List Box) := (var.pair MarkCatalogue.disks).comp emit.mapE

private theorem boxes_val (ps cs : List XY) (hp : ∀ x∈ps,good x) (hc : ∀ x∈cs,good x) :
    (∀ b∈boxes.val (ps,cs),good b.1 ∧ proper b.2) ∧
    (boxes.val (ps,cs)).map boxValue=(FaceCatalogue.catalogue (ps.map xy) (cs.map xy)).map
      (CompletionOrder.faceBox (ps.map xy) (cs.map xy)) := by
  have ⟨vals,eq⟩:=MarkCatalogue.catalogue_val ps cs hp hc
  let ds:=MarkCatalogue.disks.val (ps,cs)
  change (∀ b∈ds.map (fun d=>emit.val ((ps,cs),d)),_) ∧ _=_
  constructor
  · intro b h
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp h
    exact (emit_val ps cs d hp (vals d hd)).1
  · rw [←eq]
    change (ds.map (fun d=>emit.val ((ps,cs),d))).map boxValue=(ds.map read).map _
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun d h=>(emit_val ps cs d hp (vals d h)).2

attribute [local irreducible] boxes

def complete : Op Input (List XY) :=
  (MarkGuards.run.pair snd).comp ((fst.pair boxes).comp
    (CellBoxes.finish.comp MarkDistinct.distinct))

theorem coordinates (ps cs : List XY) (hp : ∀ x∈ps,good x) (hc : ∀ x∈cs,good x) :
    (∀ p∈complete.val (ps,cs),good p) ∧
    (complete.val (ps,cs)).map xy=CompletionTheorem.output (ps.map xy) (cs.map xy) := by
  let gs:=MarkGuards.run.val (ps,cs)
  let bs:=boxes.val (gs,cs)
  let pts:=CellBoxes.finish.val (gs,bs)
  have ⟨hg,eg⟩:=MarkGuards.guarded ps cs (fun x h=>(List.mem_append.mp h).elim (hp x) (hc x))
  have ⟨hb,eb⟩:=boxes_val gs cs hg hc
  have ⟨hv,ev⟩:=CellBoxes.exact_finish gs bs hg hb
  have runEq : complete.val (ps,cs)=MarkDistinct.distinct.val pts := by
    simp only [complete,Op.comp,Op.pair,gs,bs,pts,fst,snd]
  rw [runEq]
  refine ⟨MarkDistinct.proper_out pts hv,?_⟩
  rw [MarkDistinct.read pts hv,CompletionOrder.coordinates]
  change pts.map xy= _ at ev
  have beq : bs.map boxValue=(FaceCatalogue.catalogue (gs.map xy) (cs.map xy)).map
      (CompletionOrder.faceBox (gs.map xy) (cs.map xy)):=eb
  have geq : gs.map xy=GuardedCompletion.guarded (ps.map xy) (cs.map xy):=eg
  rw [ev,beq,geq]

end MostLikelyDelaunay.CompletionTape
