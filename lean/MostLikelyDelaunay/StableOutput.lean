-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.StabilityCharts
import MostLikelyDelaunay.GeometryObservation

namespace MostLikelyDelaunay.StableOutput
open StabilityFaces StabilityBounds StabilityCharts GeometryLabels
open IncirclePolynomial CompletionTheorem CellRealization LocalFaces

private theorem agree {a b w : ℝ} (hand : w=1 ∨ w= -1) (an : a≠0) (bn : b≠0)
    (e : decide (0< -w*a)=decide (0< -w*b)) : sameSign a b := by
  have h := decide_eq_decide.mp e
  rcases hand with rfl|rfl <;> simp at h <;> unfold sameSign <;> grind

theorem full {Q : Type*} {ps cs : List GridCurves.Point} (spec : Specification ps cs)
    (cell : Q→Cell) (cover : ∀ k∈cs.toFinset,∃ q,centre (cell q).pos=k)
    (chart : ∀ q,Chart (output ps cs) (cell q))
    (p r : Sites (Label (output ps cs))) (keep : Preserves (GridCurves.realPoint ∘ (output ps cs).get) p)
    (keep' : Preserves (GridCurves.realPoint ∘ (output ps cs).get) r)
    (gen : NoCollinear p) (gen' : NoCollinear r) (bits : Q→Bool)
    (read : ∀ q, canonical p (chart q).vertex≠0 ∧
       bits q=decide (0<(-GeometryArea.hand (cell q))*canonical p (chart q).vertex))
    (read' : ∀ q, canonical r (chart q).vertex≠0 ∧
       bits q=decide (0<(-GeometryArea.hand (cell q))*canonical r (chart q).vertex)) :
    labelledTriangles p Finset.univ=labelledTriangles r Finset.univ := by
  apply fixed spec cell cover chart p r keep keep' gen gen'
  intro q
  exact agree (GeometryArea.hand_cases _) (read q).1 (read' q).1 ((read q).2.symm.trans (read' q).2)

theorem all_labels {I : Type*} {S : Finset I} (clean : ∀ i,i∈S) {p q : Sites I}
    (h : Preserves (fun i:S => p i) (fun i:S => q i)) : Preserves p q := by
  refine ⟨fun a b c z => h.orient ⟨a,clean a⟩ ⟨b,clean b⟩ ⟨c,clean c⟩ z,
    fun a b c d z => h.incircle ⟨a,clean a⟩ ⟨b,clean b⟩ ⟨c,clean c⟩ ⟨d,clean d⟩ z⟩

end MostLikelyDelaunay.StableOutput
