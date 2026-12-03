-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RadialCorrectness
import MostLikelyDelaunay.CapSize
import MostLikelyDelaunay.TypeEvents

set_option maxHeartbeats 1200000

namespace MostLikelyDelaunay.OneCall
open MeasureTheory SingleSchedule CandidateTemplate RadialCorrectness Reduction
open GridSparseLabels GridEdgeListProducer SingleConstruction

attribute [local irreducible] SingleSchedule.bound Enumerated.sites Canonical.template
  GridSparseLabelBits.inputBits GridSparseLabels.names SingleSchedule.tolerance

theorem reduction (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (cap : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (C k : ℕ),∀ raw : List Arc,∀ (deg : Degree raw) (sim : Simple raw) (plan : Planar raw),
      let Q:=query F raw deg sim plan
      Q.n≤C*(GridSparseLabelBits.inputBits raw+1)^k ∧ Correct ν raw Q ∧
      (∃ mode,Modal ν Q.centres mode) ∧
      (∀ T,NullMeasurableSet ((observed Q.centres) ⁻¹' {T}) (Measure.pi (fun _ : Fin Q.n=>ν))) := by
  obtain ⟨F,μ,pμ,law,V⟩:=from_law ν hm pos cap radial density tail
  let := pμ
  have ac : ν≪volume := by rw [density];exact withDensity_absolutelyContinuous _ _
  obtain ⟨C,k,size⟩:=CapSize.sites_polynomial_bits F V.exponent_pos V.c_pos
  refine ⟨F,C+3,k,?_⟩
  intro raw deg sim plan Q
  refine ⟨?_,?_,exists_mode ν Q.centres,TypeEvents.event ν ac Q.centres⟩
  · dsimp only [Q,query]
    split
    · change 3≤(C+3)*_
      exact (Nat.le_add_left 3 C).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · change (Enumerated.sites raw (bound F raw)).length≤(C+3)*_
      exact (size raw (Canonical.template raw deg sim plan)).trans (Nat.mul_le_mul_right _ (Nat.le_add_right C 3))
  · dsimp only [Q,query]
    split
    · next zero => exact empty_correct ν zero
    · next nz => exact nonempty_correct _ F ν μ V law tail ac deg sim ⟨0,Nat.pos_of_ne_zero nz⟩

end MostLikelyDelaunay.OneCall
