-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GroupedContours
import MostLikelyDelaunay.RoutePreparation

namespace MostLikelyDelaunay.PreparedContours

open BarOutline BitArithmeticWords OutlineCost OrthogonalVisibility VisibilityOutline

def traceAll (w : ℕ) (bridges : List Grid) : List RoutePreparation.OutlineData →
    Meter (List (List Grid) × List Grid)
  | [] => ⟨([],bridges),4+bridges.length*(4*w+8)⟩
  | (s,points)::os =>
    let piece := runTrace w s points
    let tail := traceAll w bridges os
    ⟨(piece.val::tail.val.1,tail.val.2),piece.cost+tail.cost+piece.val.length*(4*w+8)+16⟩

theorem trace_on_corners (w : ℕ) (bs : List Bar) (es : List Grid) :
    traceAll w es (bs.map fun b => (start b,corners b))=GroupedContours.grouped w es bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,traceAll,GroupedContours.grouped,ih]

def fromPrepared (w : ℕ) (p : List RoutePreparation.OutlineData × List Grid) := traceAll w p.2 p.1

theorem prepared_run {n m : ℕ} (D : Bars n m) (cubic : DegreeThree D) :
    fromPrepared (word (bound n m+20)) (RoutePreparation.run D).val=GroupedContours.run D := by
  rw [fromPrepared,(RoutePreparation.prepare_table_exact D cubic).1]
  have mapeq : (List.ofFn (outline D)).map (fun b => (start b,corners b)) =
      List.ofFn (fun v => (start (outline D v),corners (outline D v))) := by
    rw [List.map_ofFn]; rfl
  exact mapeq ▸ trace_on_corners _ _ _

end MostLikelyDelaunay.PreparedContours
