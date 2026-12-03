-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteCells
import MostLikelyDelaunay.MarkCells

namespace MostLikelyDelaunay.SiteBlock
open WordMachine LayoutCode LayoutLists SiteFractions SiteLocal
open SiteCells MarkCells Marks

abbrev Input := (Ratio × Ratio) × CellOutput
abbrev Output := List (List XY) × List (XY × XY)

private def attach : Op (Ratio × List Tagged) (List Data) := (var : Op Data Data).mapE
def cells : Op Input (List Data) :=
  let a:=(fst.L.pair snd.L.L).comp attach
  let b:=(fst.R.pair snd.L.R).comp attach
  (a.pair b).comp app
def marks : Op Input (List Data) := (fst.L.pair snd.R).comp attach
def readMark := (lastSite native).pair (radial native)
def block : Op Input Output := (cells.comp allCells).pair (marks.comp (OpMap readMark))

theorem block_val (t u : Ratio) (s : CellOutput) (ht : t.2.n≠0) (hu : u.2.n≠0) :
    let out:=block.val ((t,u),s)
    out.1.map (List.map xy) =
      ((s.1.1.map (interpret (ratio t)))++(s.1.2.map (interpret (ratio u)))).map CellRealization.vertices ∧
    out.2.map (fun r=>(xy r.1,xy r.2))=s.2.map (fun b=>
      let c:=interpret (ratio t) b
      (GeometryLabels.site c 3,CellRealization.rotate c.dir (CellRealization.fourth c.shape c.t))) := by
  dsimp only
  constructor
  · change (((s.1.1.map (fun c=>(t,c))++s.1.2.map (fun c=>(u,c))).map (verticesCode native).val).map
      (List.map xy))=_
    simp only [List.map_append,List.map_map,Function.comp_def]
    apply congrArg₂ List.append
    · exact List.map_congr_left fun c _=>(four native (t,c) ht).1
    · exact List.map_congr_left fun c _=>(four native (u,c) hu).1
  · change ((s.2.map (fun c=>(t,c))).map readMark.val).map _=_
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun c _=>Prod.ext (last_correct native (t,c) ht).2
      (radial_correct native (t,c) ht).2

theorem canonical {n m} (D : OrthogonalVisibility.Bars n m) (t u : Ratio) (s : CellOutput)
    (ht : t.2.n≠0) (hu : u.2.n≠0)
    (cs : s.1.1.map (interpret (ratio t)) ++ s.1.2.map (interpret (ratio u))=
      CellRealization.records D (ratio t) (ratio u))
    (ms : s.2.map (interpret (ratio t))=List.ofFn (fun v=>CycleRecords.cycleRecord (ratio t) (Probability.designatedRow D v))) :
    ∃ o : Output, (execute block.tm (enc ((t,u),s)) []).val=enc o ∧
    o.1.map (List.map xy) = (CellRealization.records D (ratio t) (ratio u)).map CellRealization.vertices ∧
    o.2.map (fun r=>(xy r.1,xy r.2))=List.ofFn (fun v=>
      let c:=CycleRecords.cycleRecord (ratio t) (Probability.designatedRow D v)
      (GeometryLabels.site c 3,CellRealization.rotate c.dir (CellRealization.fourth c.shape c.t))) := by
  obtain ⟨c,p⟩:=block_val t u s ht hu
  refine ⟨block.val ((t,u),s),block.run _,cs ▸ c,?_⟩
  rw [p]
  have eq:= congrArg (List.map (fun c : CellRealization.Cell=>(GeometryLabels.site c 3,
    CellRealization.rotate c.dir (CellRealization.fourth c.shape c.t)))) ms
  simpa only [List.map_map,List.map_ofFn,Function.comp_def] using eq

def siteAndCentres : Op Input (List XY × List XY) :=
  let list:=cells
  let all:=( (konst (0:ℕ)).pair list).comp ((snd.comp (verticesCode native)).flatE)
  all.pair (list.comp (OpMap base))

theorem protected_lists (t u : Ratio) (s : CellOutput) (ht:t.2.n≠0) (hu:u.2.n≠0) :
    let xs:=cells.val ((t,u),s)
    let out:=siteAndCentres.val ((t,u),s)
    (out.1.map xy,out.2.map xy)=CellRealizationCost.construction.val (xs.map cell) ∧
      (∀ p∈out.1,good p) ∧ (∀ p∈out.2,good p) := by
  dsimp only
  let xs:=cells.val ((t,u),s)
  have all (x) (h:x∈xs) : valid x := by
    change x∈s.1.1.map (fun c=>(t,c)) ++ s.1.2.map (fun c=>(u,c)) at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨c,_,rfl⟩:=List.mem_map.mp h;exact ht
    · obtain ⟨c,_,rfl⟩:=List.mem_map.mp h;exact hu
  rw [CellRealizationCost.construction_value]
  constructor
  · apply Prod.ext
    · change (xs.flatMap (verticesCode native).val).map xy=(xs.map cell).flatMap CellRealization.vertices
      rw [List.map_flatMap,List.flatMap_map];apply List.flatMap_congr
      intro c hc
      exact (four native c (all c hc)).1
    · change (xs.map base.val).map xy=(xs.map cell).map _
      rw [List.map_map,List.map_map]
      exact List.map_congr_left fun c _=>(centre_correct (snd.L : Op Data ZGrid) c).2
  · constructor
    · intro p hp
      change p∈xs.flatMap (verticesCode native).val at hp
      obtain ⟨c,hc,hp⟩:=List.mem_flatMap.mp hp
      exact (four native c (all c hc)).2 _ hp
    · intro p hp
      change p∈xs.map base.val at hp
      obtain ⟨c,_,rfl⟩:=List.mem_map.mp hp
      exact (centre_correct (snd.L : Op Data ZGrid) c).1

end MostLikelyDelaunay.SiteBlock
