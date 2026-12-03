-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilitySites

open MeasureTheory
open scoped InnerProductSpace
namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CellRealization CycleRecords SiteProjection

def label (D : Bars n m) (t u : ℚ) (xs : List GridCurves.Point)
    (covers : ∀ p∈allSites (records D t u), p∈xs) (q : Slots D) : Fin xs.length :=
  ⟨xs.idxOf (point D t u q),List.idxOf_lt_length_of_mem (covers _ (selected_mem D t u q))⟩

theorem reads (D : Bars n m) (t u : ℚ) (xs : List GridCurves.Point)
    (covers : ∀ p∈allSites (records D t u), p∈xs) (q : Slots D) :
    xs.get (label D t u xs covers q)=point D t u q := List.getElem_idxOf ..

theorem label_inj (D : Bars n m) (t u : ℚ) (xs : List GridCurves.Point)
    (covers : ∀ p∈allSites (records D t u), p∈xs) (sites : Function.Injective (point D t u)) :
    Function.Injective (label D t u xs covers) := by
  intro i j e; exact sites ((reads _ _ _ _ _ _).symm.trans ((congrArg xs.get e).trans (reads _ _ _ _ _ _)))

theorem projected_pattern (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (laws : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : ℚ) (lam : ℝ) (xs : List GridCurves.Point)
    (covers : ∀ p∈allSites (records D t u), p∈xs) (sites : Function.Injective (point D t u))
    (s : Cells D → Bool) :
    let F:=NonconstantBlock.fieldCycles (cycle D t) (marked D H) (-lam)
    let read:=Pattern.readout (CycleMarginals.flatten F) (bridges D H u) ∘ state (label D t u xs covers)
      (fun a z => inner ℝ (directionAt D t u a) z)
    (Measure.pi fun _ : Fin xs.length => ν).real (read ⁻¹' {s}) =
      BlockModes.mass μ F (bridges D H u) s :=
  pattern_probability ν μ _ (label_inj D t u xs covers sites) _ (fun a => laws _ (direction_unit D t u a)) _ _ s

end MostLikelyDelaunay.Probability
