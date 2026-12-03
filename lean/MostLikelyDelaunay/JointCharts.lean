-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryAssembly
namespace MostLikelyDelaunay.JointCharts
open GridCurves CellRealization VoronoiSegment GeometryLabels

theorem joint {k : ℕ} (cells : Fin k→List Cell)
    (ok : ∀ i, DrawingToCells.CompletionInput (allSites (cells i)) (centres (cells i)))
    (par : ∀ i, Parameters (cells i)) (i : Fin k) (c : Cell) (mem : c∈cells i) :
    let p := fun b => allSites (cells b)
    let s := fun b => centres (cells b)
    let r := Separate.radius p s
    let P := Separate.records r p
    let S := Separate.records r s
    Nonempty (Chart (CompletionTheorem.output P S) (GeometryAssembly.moveCell r i c)) := by
  apply GeometryAssembly.assembled ok i c (par i c mem)
  · exact List.mem_map.mpr ⟨c,mem,rfl⟩
  · intro p hp
    exact List.mem_flatMap.mpr ⟨c,mem,hp⟩

end MostLikelyDelaunay.JointCharts
