-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.HullProbeMass
import MostLikelyDelaunay.GridTheorem

namespace MostLikelyDelaunay.HullProbeHalts
open LayoutCode HullProbeMass

theorem probeMass_halts : ∃ (R : TMCall.Routine) (C k : ℕ), ∀ m q : ℕ,
    GridTheorem.Halted R (enc (m,q)) (C*((enc (m,q)).length+1)^k)
      (enc (HullTargetsMass.probeMassQ m q)) := by
  obtain ⟨C,k,time⟩ := CellHalting.polynomial_steps probeMassOp.tm
  refine ⟨CellHalting.routine probeMassOp.tm, C, k, fun m q => ?_⟩
  obtain ⟨n,z,le,path,halt,e⟩ := time (enc (m,q)) []
  exact ⟨n, z, by simpa using le, path, halt,
    e.trans ((probeMassOp.run _).trans (congrArg enc (probeMassOp_val m q)))⟩

theorem probe_halts : ∃ (R : TMCall.Routine) (C k : ℕ), ∀ m q : ℕ,
    GridTheorem.Halted R (enc (m,q)) (C*((enc (m,q)).length+1)^k)
      (enc (HullTargets.probe m q)) := by
  obtain ⟨C,k,time⟩ := CellHalting.polynomial_steps probeOp.tm
  refine ⟨CellHalting.routine probeOp.tm, C, k, fun m q => ?_⟩
  obtain ⟨n,z,le,path,halt,e⟩ := time (enc (m,q)) []
  exact ⟨n, z, by simpa using le, path, halt,
    e.trans ((probeOp.run _).trans (congrArg enc (probeOp_val m q)))⟩

end MostLikelyDelaunay.HullProbeHalts
