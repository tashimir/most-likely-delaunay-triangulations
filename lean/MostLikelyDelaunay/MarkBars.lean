-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MarkBoundary

namespace MostLikelyDelaunay.MarkBars
open LayoutCode LayoutLists Marks MarkCorners
open WordMachine

abbrev BarWire := MarkCorners.BarWire
abbrev Input := List BarWire × List ZGrid

private def times : Op (ℕ × ℕ) ℕ where
  val z:=z.1*z.2
  tm:=Fold.call (Fold.side true) (Fold.side false) CompileUnary.productMachine
  run z:=by
    rw [Fold.invoke]
    change (execute _ (execute _ (CompilePair.pairWord _ _) []).val
      (execute _ (CompilePair.pairWord _ _) []).val).val=_
    rw [Fold.halves,Fold.halves]
    exact CompileUnary.product_exact _ _

def budget : Op Input ℕ :=
  let n:=fst.comp LayoutCode.length
  let m:=snd.comp LayoutCode.length
  let a:=(n.add m).add (konst 2)
  let b:=((n.add n).add m).add (konst 1)
  let g:=(((a.pair b).comp times).add a)
  let B:=((konst 100).pair g).comp times
  let extra:=B.add (konst 20)
  extra.add extra

theorem budget_val (rows : List BarWire) (bs : List ZGrid) :
    budget.val (rows,bs)=2*(OrthogonalVisibility.bound rows.length bs.length+20) := by
  change 100*((rows.length+bs.length+2)*(rows.length+rows.length+bs.length+1)+(rows.length+bs.length+2))+20+
    (100*((rows.length+bs.length+2)*(rows.length+rows.length+bs.length+1)+(rows.length+bs.length+2))+20)=_
  unfold OrthogonalVisibility.bound
  ring

private def row : Op (ℕ × BarWire) (ZGrid × List ZGrid) :=
  (snd.comp start).pair MarkBoundary.boundary

def outlines : Op Input MarkCells.ShapeInput :=
  ((budget.pair fst).comp row.mapE).pair snd

def run : Op Input MarkCells.CellOutput := outlines.comp MarkCells.records

theorem outline_exact (bs : List BarWire) (es : List ZGrid) (ok : ∀ b∈bs,
    BarOutline.Bounded (OrthogonalVisibility.bound bs.length es.length) (bar b)) :
    (outlines.val (bs,es)).1.map (fun r=>(point r.1,r.2.map point))=
      bs.map (fun b=>(BarOutline.start (bar b),BarOutline.boundary (bar b))) := by
  change (bs.map (fun b=>(start.val b,MarkBoundary.boundary.val (budget.val (bs,es),b)))).map _=_
  rw [List.map_map]
  apply List.map_congr_left
  intro b h
  simp only [Function.comp_def,start_val,budget_val,MarkBoundary.boundary_val _ _ (ok b h)]

theorem records_exact (bs : List BarWire) (es : List ZGrid) (t u : ℚ) (ok : ∀ b∈bs,
    BarOutline.Bounded (OrthogonalVisibility.bound bs.length es.length) (bar b)) :
    (run.val (bs,es)).1.1.map (interpret t) ++ (run.val (bs,es)).1.2.map (interpret u)=
      CycleRecords.cells (bs.map fun b=>BarOutline.boundary (bar b)) (es.map point) t u := by
  rw [show run.val (bs,es)=MarkCells.records.val ((outlines.val (bs,es)).1,es) from rfl]
  rw [MarkCells.cells_val]
  have rows:=congrArg (List.map Prod.snd) (outline_exact bs es ok)
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun rs=>CycleRecords.cells rs (es.map point) t u) rows

theorem marks_exact (bs : List BarWire) (es : List ZGrid) (t : ℚ) :
    (run.val (bs,es)).2.map (interpret t)=bs.map (fun b=>
      CycleRecords.cycleRecord t (DictTables.windowAtStart.val (BarOutline.start (bar b)))) := by
  rw [show run.val (bs,es)=MarkCells.records.val ((outlines.val (bs,es)).1,es) from rfl,
    MarkCells.marks_val]
  change (bs.map (fun b=>(start.val b,MarkBoundary.boundary.val (budget.val (bs,es),b)))).map _=_
  simp only [List.map_map,Function.comp_def,start_val]

theorem physical :
    ∃ (M : Machine) (C d : ℕ), ∀ x : Input,
      (execute M (enc x) []).val=enc (run.val x) ∧
      (execute M (enc x) []).val.length+(execute M (enc x) []).cost ≤ C*((enc x).length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost run.tm
  exact ⟨run.tm,C,d,fun x=>⟨run.run x,by simpa using h (enc x) []⟩⟩

theorem canonical {n m : ℕ} (D : OrthogonalVisibility.Bars n m) (bs : List BarWire) (es : List ZGrid)
    (bars : bs.map bar=List.ofFn (VisibilityOutline.outline D))
    (bridges : es.map point=List.ofFn fun e=>RouteGeometry.bridge (OrthogonalVisibility.corridor D e))
    (t u : ℚ) :
    ((run.val (bs,es)).1.1.map (interpret t) ++ (run.val (bs,es)).1.2.map (interpret u)=
      CellRealization.records D t u) ∧
    (run.val (bs,es)).2.map (interpret t)=
      List.ofFn (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow D v)) := by
  have nb : bs.length=n:= by simpa using congrArg List.length bars
  have ne : es.length=m:= by simpa using congrArg List.length bridges
  have ok (b) (hb : b∈bs) : BarOutline.Bounded (OrthogonalVisibility.bound bs.length es.length) (bar b) := by
    have mem : bar b∈List.ofFn (VisibilityOutline.outline D) := bars ▸ List.mem_map_of_mem hb
    obtain ⟨v,eq⟩:=List.mem_ofFn.mp mem
    rw [nb,ne,←eq]
    exact VisibilityOutline.outline_bounded D v
  constructor
  · rw [records_exact bs es t u ok,bridges]
    have H := congrArg (List.map BarOutline.boundary) bars
    simp only [List.map_map,List.map_ofFn,Function.comp_def] at H
    rw [H]
    rfl
  · rw [marks_exact]
    have H := congrArg (List.map (fun b=>CycleRecords.cycleRecord t
      (DictTables.windowAtStart.val (BarOutline.start b)))) bars
    simpa only [List.map_map,List.map_ofFn,Function.comp_def,DictTables.designated_at] using H

end MostLikelyDelaunay.MarkBars
