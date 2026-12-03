-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellBars
import MostLikelyDelaunay.TrackOrder
import MostLikelyDelaunay.ChartArms
import MostLikelyDelaunay.MarkBars

namespace MostLikelyDelaunay.GridCells
open WordMachine LayoutCode CellRows Marks PlaneLayoutGrid
open PlaneLayoutDrawing

def base := CellBars.tables TrackOrder.test
def chart := base.comp LatticeNormalize.normalize
def barsOnTape := chart.comp ChartArms.build
def records := barsOnTape.comp MarkBars.run

theorem base_value (P : GridInput n m) (cubic : RoutingInput.Cubic P.g) :
    base.val (points P,CellRows.edges P) = CellBars.expected P := by
  exact CellBars.tables_value _ P (fun a b=>TrackOrder.grid_before P a b) cubic

theorem normalized (P : GridInput n m) (cubic : RoutingInput.Cubic P.g) :
    chart.val (points P,CellRows.edges P) = LatticeNormalize.spec (bars (drawing P)) := by
  change LatticeNormalize.normalize.val (base.val _)=_
  rw [base_value P cubic]
  exact LatticeNormalize.exact (first (drawing P)) (last (drawing P)) (row P) (index (drawing P))
    (lower P) (upper P)

theorem canonical (P : GridInput n m) (cubic : RoutingInput.Cubic P.g) (t u : ℚ) :
    let d := bars (drawing P)
    let rs := records.val (points P,CellRows.edges P)
    rs.1.1.map (interpret t) ++ rs.1.2.map (interpret u) = CellRealization.records d t u ∧
    rs.2.map (interpret t) = List.ofFn (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow d v)) := by
  intro d rs
  let b := ChartArms.build.val (LatticeNormalize.spec d)
  have hb := ChartArms.outlines d
  have exact := MarkBars.canonical d b.1 b.2 hb.1 hb.2 t u
  have hr : rs=MarkBars.run.val b := by
    change MarkBars.run.val (ChartArms.build.val (chart.val _))=_
    rw [normalized P cubic]
  rw [hr]
  exact exact

theorem cells_and_marks : ∃ (M : Machine) (C k : ℕ), ∀ {n m} (P : GridInput n m),
    RoutingInput.Cubic P.g → ∀ t u : ℚ,
    ∃ rs : MarkCells.CellOutput,
      (execute M (tape P) []).val=enc rs ∧
      rs.1.1.map (interpret t) ++ rs.1.2.map (interpret u)=CellRealization.records (bars (drawing P)) t u ∧
      rs.2.map (interpret t)=List.ofFn (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow (bars (drawing P)) v)) ∧
      (execute M (tape P) []).val.length+(execute M (tape P) []).cost≤C*((tape P).length+1)^k := by
  obtain ⟨C,k,h⟩:=WordMachine.cost records.tm
  exact ⟨records.tm,C,k,fun {n m} P cubic t u=>⟨_,records.run _,(canonical P cubic t u).1,
    (canonical P cubic t u).2,by simpa using h (tape P) []⟩⟩

end MostLikelyDelaunay.GridCells
