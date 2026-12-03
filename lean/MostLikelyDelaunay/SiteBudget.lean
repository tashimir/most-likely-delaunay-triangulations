-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GridCells
import MostLikelyDelaunay.ScheduleParameters
import MostLikelyDelaunay.CompileCutoffResult

namespace MostLikelyDelaunay.SiteBudget
open WordMachine LayoutCode CompileUnary CompileStructural CompileCutoff
open SingleSchedule ParamSchedule ScheduleParameters CompileCutoffResult
open scoped ParamArithmetic

private def nativeBudget : Native fraction tally ParamFront.budget :=
  plusCode (plusCode (times (fixed fraction tally 96643)
    (power (plusCode (first tally tally) (fixed fraction tally 1)) 3)) (second tally tally)) (fixed fraction tally 1)

def budget : Op (ℕ×ℕ) ℕ := ⟨ParamFront.budget.val,nativeBudget.machine,nativeBudget.correct⟩
def boundOp (F : Constants) : Op ℕ ℕ :=
  let op:=ScheduleParameters.cap F (CompileCutoffResult.native ..)
  ⟨(capCode F).val,op.machine,op.correct⟩

def counts : Op CellRows.Data (ℕ×ℕ) := (fst.comp length).pair (snd.comp length)
def pairOf (F : Constants) : Op CellRows.Data (ℕ×ℕ) :=
  (counts.comp budget).comp (var.pair (boundOp F))

theorem via_grid (F : Constants) (P : PlaneLayoutGrid.GridInput n m) :
    (pairOf F).val (CellRows.points P,CellRows.edges P)=
      (ParamFront.program F).val (n,m) := by
  change (ParamFront.program F).val ((CellRows.points P).length,(CellRows.edges P).length)=_
  simp [CellRows.points,CellRows.edges]

theorem exact (F : Constants) (P : PlaneLayoutGrid.GridInput n m)
    (raw : List GridEdgeListProducer.Arc) (verts : (GridSparseLabels.names raw).length=n)
    (edges : raw.length=m) (he : 0<F.exponent) (hc : 0<F.c) :
    (pairOf F).val (CellRows.points P,CellRows.edges P)=
      (Suitable.budget raw,SingleSchedule.bound F raw) := by
  rw [via_grid,←ParamFront.correct F he hc raw]
  change (ParamFront.program F).val (n,m)=(ParamFront.program F).val
    ((GridSparseLabelBits.compress raw).val.1.length,raw.length)
  rw [(GridSparseLabelBits.compressed raw).1,verts,edges]

end MostLikelyDelaunay.SiteBudget
