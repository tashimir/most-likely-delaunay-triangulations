-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutFromGrid

namespace MostLikelyDelaunay.GridCellContactModel
open OrthogonalVisibility PlaneLayoutGrid RoutingInput PlaneLayoutDrawing GridCurves
open CellRealization RouteGeometry
open BarOutline (boundary)
open VisibilityOutline (outline)

structure Contacts {n m : ℕ} (D : OrthogonalVisibility.Bars n m) : Prop where
  distinct : (VisibilityOutline.centres D).Nodup
  simpleCycles : ∀ i : Fin n,(boundary (outline D i)).Nodup
  cycles : ∀ {i j : Fin n} {w : CycleRecords.Window} {q : Grid},
    w∈CycleRecords.windows (boundary (outline D i)) → q∈boundary (outline D j) → w.1.2≠q →
    ((∃! x : RealPoint, onCircle w.1.2 x ∧ onCircle q x) ↔ i=j ∧ (q=w.1.1 ∨ q=w.2))
  ends : ∀ e i {q}, q∈boundary (outline D i) →
    ((∃! x : RealPoint,onCircle (bridge (corridor D e)) x ∧ onCircle q x) ↔
      ∃ s : Side,i=OrthogonalOrder.atVertex D e s ∧ q=tip (corridor D e) s)
  both : ∀ e s,tip (corridor D e) s∈boundary (outline D (OrthogonalOrder.atVertex D e s))
  turns : ∀ e (s : Side), let E := corridor D e
    let z := mid E
    let w := boundary (outline D (OrthogonalOrder.atVertex D e s))
    match s with
    | .lower => OrthogonalOrder.Three (E.x,z-1) (E.x,z) (E.x-1,z) w
    | .upper => OrthogonalOrder.Three (E.x,z+3) (E.x,z+2) (E.x+1,z+2) w
  diameters : ∀ e : Fin m, let E := corridor D e
    let x := LatticePacking.centre (bridge E)
    midpointR (bridge E) (tip E .lower)=(x.1,x.2-1) ∧ midpointR (bridge E) (tip E .upper)=(x.1,x.2+1)
  isolatedBridges : ∀ {e f : Fin m},e≠f →
    ¬ ∃ x : RealPoint,closedDisk (bridge (corridor D e)) x ∧ closedDisk (bridge (corridor D f)) x
  oneBridge : ∀ (p : Grid) {e f : Fin m},
    adjacent p (bridge (corridor D e)) → adjacent p (bridge (corridor D f)) → e=f
  designated : ∀ i : Fin n, let b := outline D i
    let z : Grid := (b.left,b.level+10)
    OrthogonalOrder.Three (b.left+1,b.level+10) z (b.left-1,b.level+10) (boundary b) ∧
      ∀ e : Fin m,¬adjacent (bridge (corridor D e)) z
  disjoint : ∀ {a b : Grid}, a≠b → ∀ x : RealPoint,
    ¬(LatticePacking.sqdist x (LatticePacking.centre a)<1 ∧ LatticePacking.sqdist x (LatticePacking.centre b)<1)
  noTriple : ∀ {a b c : Grid},a≠b → a≠c → b≠c → ∀ x : RealPoint,¬(closedDisk a x ∧ closedDisk b x ∧ closedDisk c x)

theorem of_clear (D : OrthogonalVisibility.Bars n m) (ok : Clear D) : Contacts D where
  distinct := centres_nodup D ok
  simpleCycles := RouteRanked.nodup D ok
  cycles := cycle_tangencies D ok
  ends := bridge_tangencies D ok
  both := fun e s => by
    have h := OrthogonalSolid.tip_boundary D e s
    cases s <;> simpa [OrthogonalOrder.atVertex] using h
  turns := OrthogonalOrder.bridge_turn D ok
  diameters := fun e => bridge_diameter (corridor D e)
  isolatedBridges := bridges_do_not_touch D ok
  oneBridge := at_most_one_bridge D ok
  designated := fun i => ⟨OrthogonalOrder.designated_turn D ok i,(canonical_designated D ok i 0 0).2.2⟩
  disjoint := disjoint_interiors
  noTriple := no_triple_disk

theorem centres_exact (D : OrthogonalVisibility.Bars n m) (t u : ℚ) :
    CellRealization.centres (records D t u)=(VisibilityOutline.centres D).map centre := by
  have pos := CycleRecords.positions (List.ofFn fun v => boundary (outline D v))
    (List.ofFn fun e => bridge (corridor D e)) t u
  have eq := congrArg (List.map centre) pos
  simpa only [records,CellRealization.centres,VisibilityOutline.centres,BarOutline.allCentres,
    List.flatMap_def,List.map_map,List.map_ofFn,Function.comp_def] using eq

theorem evaluated (g : GridInput n m) (flat : meetsOnlyAtEnds g) (cubic : Cubic g.g) (t u : ℚ) :
    let D := bars (drawing g)
    let x := PlaneLayoutFromGrid.run n m (PlaneLayoutGridTables.input g) t u
    Represents D g.g ∧ Clear D ∧ Contacts D ∧
      x.val=(allSites (records D t u),(VisibilityOutline.centres D).map centre) := by
  let d := drawing g
  let D := bars d
  have rep := represents g
  have graph := degree_preserved rep cubic
  have d3 : Cubic (edges d) := fun v => (Nat.add_comm _ _).trans (graph v)
  have good := clear d (rows g) (no_crossings g flat) (has_incident d d3)
  refine ⟨rep,good,of_clear D good,?_⟩
  let E := List.ofFn (fun e => (((lower g e).val:ℚ),((upper g e).val:ℚ)))
  have ends : PlaneLayoutFromGrid.labels E=ContactLayoutFromDrawing.endpoints D := by
    simp [PlaneLayoutFromGrid.labels,E,ContactLayoutFromDrawing.endpoints,D,bars,d,drawing,List.map_ofFn,Function.comp_def]
  have eq := (ContactLayoutFromDrawing.evaluated D graph t u).1.trans (DrawingToCells.actual_sites D graph t u)
  change (PlaneLayoutFromGrid.run n m (PlaneLayoutGridTables.input g) t u).val=_
  dsimp only [PlaneLayoutFromGrid.run]
  rw [PlaneLayoutGridTables.prepare_exact g]
  change (PlaneLayoutCompletion.run n m (PlaneLayoutTables.input d) (PlaneLayoutFromGrid.labels E) t u).val=_
  rw [ends]
  dsimp only [PlaneLayoutCompletion.run]
  rw [PlaneLayoutTables.table_exact d (rows g) d3]
  exact eq.trans (congrArg (fun zs => (allSites (records D t u),zs)) (centres_exact D t u))

end MostLikelyDelaunay.GridCellContactModel
