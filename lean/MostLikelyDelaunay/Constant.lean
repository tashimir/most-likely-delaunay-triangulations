-- Supports "Heavy tails with finite logarithmic moments and no positive radial moment" in the paper.
import MostLikelyDelaunay.RepeatedSubstitution

namespace MostLikelyDelaunay.Relative
open SingleSchedule Reduction GraphShape MeasureTheory RepeatedCorrect

theorem every_triangulation (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1) :
    ∃ (F : Constants) (k : ℕ),∀ g : Graph, let Q:=semantic F k g
      ∀ top : Faces Q.n, Modal ν Q.centres top → ∀ T : Faces Q.n,
        (2:ℝ)^(-((Q.n:ℝ)^(1-ε)))*probability ν Q.centres top ≤ probability ν Q.centres T →
        Original.maximum g.raw (Q.decode T) := by
  obtain ⟨F,k,_,_,proof⟩:=decaying_factor ν hm pos upper radial density tail hε lε
  refine ⟨F,k,fun g top modal T near=>?_⟩
  apply (proof g).2.2.2.2.1 T
  apply (relative_to_maximum ν _ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) modal T).2
  exact near

theorem constant_factor (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (_ : c≤1) :
    ∃ (F : Constants) (k C d : ℕ),ReductionAt ν (fun _=>c) F k C d := by
  obtain ⟨F,μ,prob,law,V⟩:=from_law ν hm pos upper radial density tail
  let :=prob
  obtain ⟨k,_,hk⟩:=RepeatedSchedule.choose_constant c hc
  have ac:ν≪volume:=by rw [density];exact withDensity_absolutelyContinuous _ _
  exact ⟨F,k,fixed F k _ (fun _=>hc) (fun m b _ _=>hk F m b) ν μ V law tail ac⟩

end MostLikelyDelaunay.Relative
