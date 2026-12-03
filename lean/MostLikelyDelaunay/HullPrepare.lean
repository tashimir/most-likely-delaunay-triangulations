-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullPrepareMachine
import MostLikelyDelaunay.HullPrepareSpec

namespace MostLikelyDelaunay.HullPrepare
open TMCall LayoutCode BinaryOps HullEdgePolynomial
open HullSpec HullPrepareTargets HullPrepareMachine

theorem prepare (probeOp : Op (ℕ×ℕ) ℚ) (shiftsOp : Op ((ℚ×ℚ×N×ℕ)×List N) (List ℚ))
    (scaleOp : Op (Edge×ℕ×ℕ×ℕ×N×N) ℚ)
    (hp : ProbeSpec probeOp) (hs : ShiftsSpec shiftsOp) (hsc : ScaleSpec scaleOp) :
    ∃ (R : Routine) (C k : ℕ),∀ (a : List ℕ) (T : ℕ),
      GridTheorem.Halted R (enc (input a T)) (C*((enc (input a T)).length+1)^k)
        (enc (HullPreparation probeOf shiftsOf a T)) ∧
      (0<a.length → HullInstanceSpec a T (HullPreparation probeOf shiftsOf a T)) := by
  obtain ⟨R,C,k,h⟩:=prepare_halts probeOp shiftsOp scaleOp hp hs hsc
  exact ⟨R,C,k,fun a T=>⟨h a T,fun hm=>HullPrepareSpec.prepare_spec a T hm⟩⟩

end MostLikelyDelaunay.HullPrepare
