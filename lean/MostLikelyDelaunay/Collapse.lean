-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.MachineModel
import MostLikelyDelaunay.RandomizedGuarantee
import MostLikelyDelaunay.ClassesNative

namespace MostLikelyDelaunay.Collapse
open MeasureTheory Classes MachineModel ClassesEncoding OneCallDecision
open RandomizedSolver Relative FairCoins SingleSchedule

def SourceHard := Hard basis yes

theorem from_reduction (ν : Measure ℂ) (rate : ℕ→ℝ) (F : Constants) (k C d : ℕ)
    (red : ReductionAt ν rate F k C d) (p : Coded.Algorithm)
    (approx : Accurate ν rate (Coded.solver p)) (hard : SourceHard) :
    NP basis=RP basis := by
  let i:GraphCode:=⟨F,k,p⟩
  exact collapse basis yes hard i
    (fun x no t=>never F k (Coded.solver p) x no (List.ofFn t))
    (Randomized.often ν rate F k C d red _ approx)

theorem independent_set_decider (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fraction ε) p) :
    ∃ i : GraphCode, (∀ x,¬yes x → ∀ t,(basis.graph i).accept x t=false) ∧
      (∀ x,yes x → TwoThirds (fun t=>(basis.graph i).accept x t=true)) := by
  obtain ⟨F,k,C,d,red⟩:=decaying_factor ν hm pos upper radial density tail hε lε
  refine ⟨⟨F,k,p⟩,fun x no t=>never F k _ x no (List.ofFn t),?_⟩
  exact Randomized.often ν _ F k C d red _ ((RandomizedGuarantee.guarantee_iff ν _
    (fun _=>le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) p).1 approx)

theorem np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fraction ε) p)
    (hard : SourceHard) : NP basis=RP basis := by
  obtain ⟨i,never,often⟩:=independent_set_decider ν hm pos upper radial density tail hε lε p approx
  exact collapse basis yes hard i never often

theorem constant_np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1)
    (p : Coded.Algorithm) (approx : Accurate ν (fun _=>c) (Coded.solver p))
    (hard : SourceHard) : NP basis=RP basis := by
  obtain ⟨F,k,C,d,red⟩:=constant_factor ν hm pos upper radial density tail hc lc
  exact from_reduction ν _ F k C d red p approx hard

theorem word_machine_np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (approx : RandomizedGuarantee.Guarantee ν (fraction ε) p)
    (hard : ClassesNative.NativeHard basis yes)
    (compiles : ClassesNative.Compilation basis) :
    ClassesNative.NativeNP=ClassesNative.NativeRP := by
  obtain ⟨i,never,often⟩:=independent_set_decider ν hm pos upper radial density tail hε lε p approx
  exact ClassesNative.collapse basis yes hard compiles i never often

end MostLikelyDelaunay.Collapse
