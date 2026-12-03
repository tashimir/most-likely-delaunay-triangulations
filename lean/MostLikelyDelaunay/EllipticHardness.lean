-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticOutput
import MostLikelyDelaunay.EllipticPhysicalSemantic

namespace MostLikelyDelaunay.EllipticHardness
open MeasureTheory SingleSchedule Relative EllipticLaw

theorem elliptic_reductions (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (rot : RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : Constants,
      (∀ c : ℝ, 0<c → c≤1 → ∃ k C d : ℕ, ReductionAt (ν.map M) (fun _=>c) F k C d) ∧
      (∀ ε : ℝ, 0<ε → ε<1 → ∃ k C d : ℕ, ReductionAt (ν.map M) (fraction ε) F k C d) := by
  obtain ⟨F,p,V⟩:=from_law M ν rot mf nonneg cap pdf tail
  let := p
  let : IsProbabilityMeasure (ν.map M) := (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance
  refine ⟨F,?_,?_⟩
  · intro c pos _
    obtain ⟨k,_,hk⟩:=RepeatedSchedule.choose_constant c pos
    refine ⟨k,EllipticOutput.fixed F k _ (fun _=>pos) (fun m b _ _=>hk F m b) M ν _ V ?_⟩
    intro raw A r a
    exact EllipticPhysicalSemantic.nonempty_correct F A r a M ν _ V (common ν rot)
  · intro ε hε lε
    obtain ⟨k,_,hk⟩:=RepeatedSchedule.choose_degree hε lε
    refine ⟨k,EllipticOutput.fixed F k _ (fun _=>Real.rpow_pos_of_pos (by norm_num) _) (hk F) M ν _ V ?_⟩
    intro raw A r a
    exact EllipticPhysicalSemantic.nonempty_correct F A r a M ν _ V (common ν rot)

end MostLikelyDelaunay.EllipticHardness
