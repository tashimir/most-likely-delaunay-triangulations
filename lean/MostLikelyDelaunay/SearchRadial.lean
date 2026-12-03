-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SearchCore
import MostLikelyDelaunay.Constant

namespace MostLikelyDelaunay.SearchRadial
open MeasureTheory SingleSchedule SearchCore
open Recovery (PhysicalSearch CanonicalTime)
open Relative (fraction)

theorem constant_factor (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1) :
    ∃ (F : Constants) (k : ℕ),PhysicalSearch ν (fun _=>c) F k ∧ CanonicalTime ν (fun _=>c) F k ∧
      GenericQuery F k := by
  obtain ⟨F,k,C,d,red⟩:=Relative.constant_factor ν hm pos upper radial density tail hc lc
  exact ⟨F,k,of_reduction red⟩

theorem exact_mode (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (k : ℕ),PhysicalSearch ν (fun _=>1) F k ∧ CanonicalTime ν (fun _=>1) F k ∧
      GenericQuery F k :=
  constant_factor ν hm pos upper radial density tail one_pos le_rfl

theorem exact_mode_modal (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (k : ℕ),ModalSearch ν F k ∧ ModalTime ν F k ∧ GenericQuery F k := by
  obtain ⟨F,k,s,t,g⟩:=exact_mode ν hm pos upper radial density tail
  exact ⟨F,k,modal_search.1 s,modal_time.1 t,g⟩

theorem decaying_factor (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1) :
    ∃ (F : Constants) (k : ℕ),PhysicalSearch ν (fraction ε) F k ∧ CanonicalTime ν (fraction ε) F k ∧
      GenericQuery F k := by
  obtain ⟨F,k,C,d,red⟩:=Relative.decaying_factor ν hm pos upper radial density tail hε lε
  exact ⟨F,k,of_reduction red⟩

end MostLikelyDelaunay.SearchRadial
