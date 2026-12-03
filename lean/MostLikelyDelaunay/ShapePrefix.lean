-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Canonical
import MostLikelyDelaunay.PolynomialBounds

namespace MostLikelyDelaunay.ShapePrefix
open BarOutline FaceCost BitArithmeticWords PlaneLayoutGrid PlaneLayoutDrawing VisibilityOutline
open OrthogonalVisibility GridEdgeListProducer GridSparseLabels SingleConstruction

abbrev Layout := PlaneLayoutGridTables.Input
abbrev Corners := List RoutePreparation.OutlineData × List Grid
abbrev Paths := List (List Grid) × List Grid

def prefixRows (n m : ℕ) (x : Layout) : Meter (Corners × Paths) :=
  let pre:=PlaneLayoutGridTables.program
  let data:=pre.val x
  let lay:=PlaneLayoutTables.program
  let table:=lay.val data.1
  let setup:=RouteWordSetup.run n m
  let norm:=OrthogonalCost.normalize
  let prep:=RoutePreparation.fromColumns setup.val.1 (norm.val table) (PlaneLayoutFromGrid.labels data.2)
  let paths:=PreparedContours.fromPrepared setup.val.2 prep.val
  ⟨(prep.val,paths.val),pre.cost x+8*(width data.2+1)+lay.cost data.1+
    setup.cost+norm.cost table+prep.cost+paths.cost⟩

theorem prefix_cost (n m : ℕ) (x : Layout) :
    (prefixRows n m x).cost≤(PlaneLayoutFromGrid.run n m x (1/8) (1/8)).cost := by
  dsimp only [prefixRows,PlaneLayoutFromGrid.run,PlaneLayoutCompletion.run,ContactLayoutFromDrawing.fromTables]
  omega

theorem prefix_value (P : GridInput n m) (cubic : RoutingInput.Cubic P.g) :
    let D:=bars (drawing P)
    (prefixRows n m (PlaneLayoutGridTables.input P)).val=
    ((List.ofFn (fun v=>(start (outline D v),corners (outline D v))),LayoutBitBound.bridges D),
      LayoutBitBound.cycles D,LayoutBitBound.bridges D) := by
  intro D
  let E := List.ofFn fun e => (((lower P e).val:ℚ),((upper P e).val:ℚ))
  have gd:=RoutingInput.degree_preserved (PlaneLayoutGrid.represents P) cubic
  have deg : RoutingInput.Cubic (edges (drawing P)) :=
    fun v => (Nat.add_comm _ _).trans (gd v)
  have lbl : PlaneLayoutFromGrid.labels E=ContactLayoutFromDrawing.endpoints D := by
    simp [PlaneLayoutFromGrid.labels,E,ContactLayoutFromDrawing.endpoints,D,bars,drawing,List.map_ofFn,Function.comp_def]
  have cols:=PlaneLayoutTables.table_exact (drawing P) (rows P) deg
  have d3 : DegreeThree D:=gd
  have pre : (RoutePreparation.afterNormalization D).val=(RoutePreparation.run D).val :=
    (RoutePreparation.from_normalized D).1
  have shape: (RoutePreparation.run D).val=
    (List.ofFn (fun v=>(start (outline D v),corners (outline D v))),LayoutBitBound.bridges D) :=
    (RoutePreparation.prepare_table_exact D d3).1
  have trace: (PreparedContours.fromPrepared (OutlineCost.word (bound n m+20)) (RoutePreparation.run D).val).val=
    (LayoutBitBound.cycles D,LayoutBitBound.bridges D) := by
    rw [PreparedContours.prepared_run D d3];exact (GroupedContours.exact_layout D d3).1
  dsimp only [prefixRows]
  rw [PlaneLayoutGridTables.prepare_exact,cols,(RouteWordSetup.setup n m).1]
  change (RoutePreparation.afterNormalization D).val=_ at pre
  change ( (RoutePreparation.fromColumns _ (OrthogonalCost.normalize.val (OrthogonalCost.data D)) (PlaneLayoutFromGrid.labels E)).val,_) = _
  rw [lbl]
  change ((RoutePreparation.afterNormalization D).val,(PreparedContours.fromPrepared _ (RoutePreparation.afterNormalization D).val).val)=_
  rw [pre,trace,shape]

theorem canonical_bars {raw : List Arc} (deg : Degree raw) (sim : Simple raw) (plan : Planar raw)
    {out : Output (encoded raw)} (done : compute (encoded raw)=some out) :
    (Canonical.template raw deg sim plan).D=bars (drawing out.grid) := by
  exact congrArg (fun o : Output (encoded raw) => bars (drawing o.grid))
    (Option.get_of_eq_some (Canonical.succeeds deg sim plan) done)

end MostLikelyDelaunay.ShapePrefix
