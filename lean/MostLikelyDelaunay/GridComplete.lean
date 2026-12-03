-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.AmpAllCode
import MostLikelyDelaunay.AmpTheorem
import MostLikelyDelaunay.RichOutput
import MostLikelyDelaunay.GridSites
import MostLikelyDelaunay.SiteDrawing

namespace MostLikelyDelaunay.GridComplete
open MeasureTheory SingleSchedule LayoutCode GridAssembly
open PlaneLayoutGrid PlaneLayoutDrawing

theorem from_grid (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ → ℝ}
    (hm : Measurable f) (pos : ∀ z, 0 ≤ f z) {K : ℝ} (upper : ∀ z, f z ≤ K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (R : TMCall.Routine) (C k : ℕ),
      ∀ (g : GraphShape.Graph) (p : Grid g),
        RoutingInput.Cubic p.g → bars (drawing p)=(GraphShape.template g).D →
        let w := CellRows.tape p
        ∃ out : RichOutput.Rich, RichOutput.describes F g out ∧
          (∀ block ∈ out.2, ∀ cell ∈ block, cell.length=4) ∧
          GridTheorem.Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨F,R,C,k,h⟩ := RichOutput.fixed_law ν hm pos upper radial density tail
  refine ⟨F,R,C,k,?_⟩
  intro g p hc hb w
  obtain ⟨out,correct,stops⟩ := h g p hc hb
  exact ⟨out,correct,fun _ mem _ hit=>RichOutput.four_returned F g correct mem hit,stops⟩

end MostLikelyDelaunay.GridComplete
