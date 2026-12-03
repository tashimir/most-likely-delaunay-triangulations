-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.DeterministicSolver
import MostLikelyDelaunay.EllipticHardness
import MostLikelyDelaunay.PlanarGaussian

namespace MostLikelyDelaunay.DeterministicTheorems
open MeasureTheory ClassesNative MachineModel OneCallDecision Relative SingleSchedule
open EllipticLaw DeterministicClass DeterministicSolver

def Scheme (ν : Measure ℂ) : Prop :=
  ∀ ε : ℝ,0<ε → ε<1 → ∃ p : Coded.Algorithm,Deterministic p ∧ Approximates ν (fun _=>1-ε) p

theorem scheme_np_eq_p {ν : Measure ℂ}
    (fixed : ∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → Approximates ν (fun _=>c) p → NativeNP=NativeP)
    (scheme : Scheme ν) : NativeNP=NativeP := by
  obtain ⟨p,det,approx⟩:=scheme (1/2) (by norm_num) (by norm_num)
  exact fixed (1-1/2) (by norm_num) (by norm_num) p det approx

theorem unless_p_eq_np {ν : Measure ℂ}
    (fixed : ∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → Approximates ν (fun _=>c) p → NativeNP=NativeP)
    (decay : ∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → Approximates ν (fraction ε) p → NativeNP=NativeP)
    (separate : NativeNP≠NativeP) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → ¬Approximates ν (fun _=>c) p) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → ¬Approximates ν (fraction ε) p) ∧ ¬Scheme ν :=
  ⟨fun c hc lc p det approx=>separate (fixed c hc lc p det approx),
    fun ε hε lε p det approx=>separate (decay ε hε lε p det approx),
    fun scheme=>separate (scheme_np_eq_p fixed scheme)⟩

theorem constant_np_eq_p (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {c : ℝ} (hc : 0<c) (lc : c≤1)
    (p : Coded.Algorithm) (det : Deterministic p) (approx : Approximates ν (fun _=>c) p)
    (hard : NativeHard basis yes) : NativeNP=NativeP := by
  obtain ⟨F,k,C,d,red⟩:=constant_factor ν hm pos upper radial density tail hc lc
  exact np_eq_p_of_approximates (fun _=>hc.le) red det approx hard

theorem decaying_np_eq_p (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (p : Coded.Algorithm) (det : Deterministic p) (approx : Approximates ν (fraction ε) p)
    (hard : NativeHard basis yes) : NativeNP=NativeP := by
  obtain ⟨F,k,C,d,red⟩:=decaying_factor ν hm pos upper radial density tail hε lε
  exact np_eq_p_of_approximates (fun _=>(Real.rpow_pos_of_pos (by norm_num) _).le) red det approx hard

theorem scheme_np_eq_p_radial (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes)
    (scheme : Scheme ν) : NativeNP=NativeP :=
  scheme_np_eq_p (fun _ hc lc p det approx=>
    constant_np_eq_p ν hm pos upper radial density tail hc lc p det approx hard) scheme

theorem radial_unless_p_eq_np (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes)
    (separate : NativeNP≠NativeP) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → ¬Approximates ν (fun _=>c) p) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → ¬Approximates ν (fraction ε) p) ∧ ¬Scheme ν :=
  unless_p_eq_np (fun _ hc lc p det approx=>constant_np_eq_p ν hm pos upper radial density tail hc lc p det approx hard)
    (fun _ hε lε p det approx=>decaying_np_eq_p ν hm pos upper radial density tail hε lε p det approx hard) separate

theorem gaussian_np_eq_p (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p →
      Approximates PlanarGaussian.law (fun _=>c) p → NativeNP=NativeP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p →
      Approximates PlanarGaussian.law (fraction ε) p → NativeNP=NativeP) ∧
    (Scheme PlanarGaussian.law → NativeNP=NativeP) := by
  have fixed : ∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p →
      Approximates PlanarGaussian.law (fun _=>c) p → NativeNP=NativeP :=
    fun _ hc lc p det approx=>constant_np_eq_p PlanarGaussian.law PlanarGaussian.measurable_density
      PlanarGaussian.density_nonneg PlanarGaussian.density_bound PlanarGaussian.radial
      PlanarGaussian.law_eq_withDensity PlanarGaussian.tail hc lc p det approx hard
  refine ⟨fixed,fun _ hε lε p det approx=>?_,scheme_np_eq_p fixed⟩
  exact decaying_np_eq_p PlanarGaussian.law PlanarGaussian.measurable_density
    PlanarGaussian.density_nonneg PlanarGaussian.density_bound PlanarGaussian.radial
    PlanarGaussian.law_eq_withDensity PlanarGaussian.tail hε lε p det approx hard

theorem elliptic_np_eq_p (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (rot : RotationInvariant ν) {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ}
    (cap : ∀ x,f x≤G) (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → Approximates (ν.map M) (fun _=>c) p → NativeNP=NativeP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → Approximates (ν.map M) (fraction ε) p → NativeNP=NativeP) ∧
    (Scheme (ν.map M) → NativeNP=NativeP) := by
  let : IsProbabilityMeasure (ν.map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance
  obtain ⟨F,constant,decay⟩:=EllipticHardness.elliptic_reductions M ν rot mf nonneg cap pdf tail
  have fixed : ∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p →
      Approximates (ν.map M) (fun _=>c) p → NativeNP=NativeP := by
    intro c hc lc p det approx
    obtain ⟨k,C,d,red⟩:=constant c hc lc
    exact np_eq_p_of_approximates (fun _=>hc.le) red det approx hard
  refine ⟨fixed,fun ε hε lε p det approx=>?_,scheme_np_eq_p fixed⟩
  obtain ⟨k,C,d,red⟩:=decay ε hε lε
  exact np_eq_p_of_approximates (fun _=>(Real.rpow_pos_of_pos (by norm_num) _).le) red det approx hard

theorem elliptic_unless_p_eq_np (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (rot : RotationInvariant ν) {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ}
    (cap : ∀ x,f x≤G) (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (hard : NativeHard basis yes)
    (separate : NativeNP≠NativeP) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → ¬Approximates (ν.map M) (fun _=>c) p) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → ¬Approximates (ν.map M) (fraction ε) p) ∧
    ¬Scheme (ν.map M) :=
  let h:=elliptic_np_eq_p M ν rot mf nonneg cap pdf tail hard
  unless_p_eq_np h.1 h.2.1 separate

end MostLikelyDelaunay.DeterministicTheorems
