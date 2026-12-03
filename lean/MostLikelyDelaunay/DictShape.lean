-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GridCells
import MostLikelyDelaunay.RepeatedConcreteChart

namespace MostLikelyDelaunay.DictShape
open LayoutCode LayoutLists BinaryOps Marks CellRows
open PlaneLayoutGrid PlaneLayoutDrawing Probability
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

abbrev InputRow := ZGrid × List ZGrid
abbrev NamedRow := N × (Tagged × List Tagged)
abbrev Shape := List NamedRow × List Tagged

private def atRow : Op ((List N × List InputRow) × ℕ) NamedRow :=
  let nm:=(snd.pair fst.L).comp (get (N.mk 0))
  let row:=(snd.pair fst.R).comp (get (default : InputRow))
  nm.pair ((row.L.comp Marks.marked).pair (row.R.comp MarkCells.allRows))

def shapes : Op (List N × Data) Shape :=
  let out:=snd.comp (GridCells.barsOnTape.comp MarkBars.outlines)
  let rows:=(fst.pair out.L).pair (fst.comp (LayoutCode.length.comp LayoutFrameTools.range))
  (rows.comp atRow.mapE).pair (out.R.comp (OpMap Marks.bridge))

def view (t : ℚ) (s : NamedRow) := (s.1.n,interpret t s.2.1,s.2.2.map (interpret t))
def spec (D : OrthogonalVisibility.Bars n m) (labels : Fin n→ℕ) (t : ℚ) (i : Fin n) :=
  (labels i,CycleRecords.cycleRecord t (designatedRow D i),(rows D i).map (CycleRecords.cycleRecord t))

private theorem mapped [Rep α] (d : α) (f : α→β) (xs : List α) (v : Fin n→β)
    (h : xs.map f=List.ofFn v) (i : Fin n) : f ((get d).val (i.val,xs))=v i := by
  have len : xs.length=n:=by simpa using congrArg List.length h
  have hi : i.val<xs.length:=len.symm ▸ i.isLt
  have eq:=congrArg (fun l : List β=>l[i.val]?) h
  change f ((xs.drop i.val).headD d)=_
  simpa [List.headD_eq_head?_getD,List.head?_drop,hi] using eq

theorem canonical (P : GridInput n m) (cubic : RoutingInput.Cubic P.g)
    (ns : List N) (labels : Fin n→ℕ) (hn : ns.map N.n=List.ofFn labels) (t u : ℚ) :
    let D:=bars (drawing P)
    let s:=shapes.val (ns,points P,CellRows.edges P)
    s.1.map (view t)=List.ofFn (spec D labels t) ∧
    s.2.map (interpret u)=List.ofFn fun e=>CellRealization.bridgeCell (RouteGeometry.bridge (OrthogonalVisibility.corridor D e)) u := by
  intro D s
  let b:=ChartArms.build.val (LatticeNormalize.spec D)
  let o:=MarkBars.outlines.val b
  have hb:=ChartArms.outlines D
  have nb : b.1.length=n:=by simpa using congrArg List.length hb.1
  have ne : b.2.length=m:=by simpa using congrArg List.length hb.2
  have ok (x) (hx : x∈b.1) : BarOutline.Bounded (OrthogonalVisibility.bound b.1.length b.2.length) (MarkCorners.bar x) := by
    have mem : MarkCorners.bar x∈List.ofFn (VisibilityOutline.outline D) :=hb.1 ▸ List.mem_map_of_mem hx
    obtain ⟨v,eq⟩:=List.mem_ofFn.mp mem
    rw [nb,ne,←eq];exact VisibilityOutline.outline_bounded D v
  have ob:=MarkBars.outline_exact b.1 b.2 ok
  have ao:=congrArg (List.map (fun x=>(BarOutline.start x,BarOutline.boundary x))) hb.1
  simp only [List.map_map,List.map_ofFn,Function.comp_def] at ao
  have oo : o.1.map (fun r=>(point r.1,r.2.map point))=List.ofFn
      (fun i=>(BarOutline.start (VisibilityOutline.outline D i),BarOutline.boundary (VisibilityOutline.outline D i))) :=ob.trans ao
  have grid : GridCells.barsOnTape.val (points P,CellRows.edges P)=b := by
    change ChartArms.build.val (GridCells.chart.val _)=_; rw [GridCells.normalized P cubic]
  constructor
  · change ((List.range ns.length).map (fun i=>atRow.val ((ns,(MarkBars.outlines.val
      (GridCells.barsOnTape.val (points P,CellRows.edges P))).1),i))).map (view t)=_
    rw [grid,List.map_map]
    have len : ns.length=n:=by simpa using congrArg List.length hn
    apply List.ext_getElem
    · simp [len]
    · intro j hj _
      have hj' : j<n:=by simpa [len] using hj
      let i : Fin n:=⟨j,hj'⟩
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Function.comp_apply]
      let r:=(get (default:InputRow)).val (j,o.1)
      have H:=mapped (default:InputRow) _ o.1 _ oo i
      change (point r.1,r.2.map point)=_ at H
      change (((get (N.mk 0)).val (j,ns)).n,interpret t (Marks.marked.val r.1),
        (MarkCells.allRows.val r.2).map (interpret t))=_
      rw [mapped (N.mk 0) N.n ns labels hn i,mark_designated D i r.1 (congrArg Prod.fst H) t,
        MarkCells.allRows_val,show r.2.map point=BarOutline.boundary (VisibilityOutline.outline D i) from congrArg Prod.snd H]
      rfl
  · change ((GridCells.barsOnTape.val (points P,CellRows.edges P)).2.map Marks.bridge.val).map (interpret u)=_
    rw [grid,List.map_map]
    simpa only [List.map_map,List.map_ofFn,Function.comp_def,Marks.bridge_val] using
      congrArg (List.map (fun p=>CellRealization.bridgeCell p u)) hb.2

end MostLikelyDelaunay.DictShape
