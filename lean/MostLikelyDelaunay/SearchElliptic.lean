-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SearchCore
import MostLikelyDelaunay.EllipticHardness

namespace MostLikelyDelaunay.SearchElliptic
open MeasureTheory SingleSchedule EllipticLaw SearchCore
open Recovery (PhysicalSearch CanonicalTime)
open Relative (fraction)

theorem constant_and_decaying_factors (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (rot : RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : Constants,
      (∀ c : ℝ, 0<c → c≤1 → ∃ k : ℕ, PhysicalSearch (ν.map M) (fun _=>c) F k ∧
        CanonicalTime (ν.map M) (fun _=>c) F k ∧ GenericQuery F k) ∧
      (∀ ε : ℝ, 0<ε → ε<1 → ∃ k : ℕ, PhysicalSearch (ν.map M) (fraction ε) F k ∧
        CanonicalTime (ν.map M) (fraction ε) F k ∧ GenericQuery F k) := by
  obtain ⟨F,constant,decay⟩:=EllipticHardness.elliptic_reductions M ν rot mf nonneg cap pdf tail
  refine ⟨F,fun c hc lc=>?_,fun ε hε lε=>?_⟩
  · obtain ⟨k,C,d,red⟩:=constant c hc lc
    exact ⟨k,of_reduction red⟩
  · obtain ⟨k,C,d,red⟩:=decay ε hε lε
    exact ⟨k,of_reduction red⟩

theorem exact_mode (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (rot : RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (k : ℕ),ModalSearch (ν.map M) F k ∧ ModalTime (ν.map M) F k ∧
      GenericQuery F k := by
  obtain ⟨F,constant,_⟩:=constant_and_decaying_factors M ν rot mf nonneg cap pdf tail
  obtain ⟨k,s,t,g⟩:=constant 1 one_pos le_rfl
  exact ⟨F,k,modal_search.1 s,modal_time.1 t,g⟩

end MostLikelyDelaunay.SearchElliptic
