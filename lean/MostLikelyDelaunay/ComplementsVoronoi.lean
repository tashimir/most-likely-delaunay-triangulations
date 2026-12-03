-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.VoronoiSearch
import MostLikelyDelaunay.DeterministicTheorems
import MostLikelyDelaunay.EllipticRandomized

namespace MostLikelyDelaunay.ComplementsVoronoi
open MeasureTheory WordMachine LayoutCode FairCoins RandomizedSolver
open HardnessCore VoronoiSearch EllipticLaw
open VoronoiMachine (VWire fval backward)
open ClassesNative DeterministicClass DeterministicSolver DecoderBits
open Relative (fraction)

theorem elliptic_voronoi_search_np_hard (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (rot : RotationInvariant ν)
    {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ} (cap : ∀ x,f x≤G)
    (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (VModeSearch (ν.map M)) ∧
    (∀ c : ℝ, 0<c → c≤1 → SearchHard (VSearch (ν.map M) (fun _=>c))) ∧
    (∀ ε : ℝ, 0<ε → ε<1 → SearchHard (VSearch (ν.map M) (fraction ε))) := by
  have : IsProbabilityMeasure (ν.map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance
  obtain ⟨mode,constant,decay⟩:=HardnessTheorems.elliptic_mode_search_np_hard M ν rot mf nonneg cap pdf tail hard
  exact ⟨voronoi_mode_hard_iff.2 mode,
    fun c hc lc=>(voronoi_search_hard_iff (fun _=>hc)).2 (constant c hc lc),
    fun ε hε lε=>(voronoi_search_hard_iff (HardnessTheorems.fraction_pos ε)).2 (decay ε hε lε)⟩

theorem decaying_factor (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (VSearch ν (fraction ε)) :=
  (voronoi_search_hard_iff (HardnessTheorems.fraction_pos ε)).2
    (HardnessTheorems.decaying_factor ν hm pos upper radial density tail hε lε hard)

theorem gaussian_factor {c : ℝ} (hc : 0<c) (lc : c≤1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (VSearch PlanarGaussian.law (fun _=>c)) :=
  (voronoi_search_hard_iff (fun _=>hc)).2 (HardnessTheorems.gaussian_factor hc lc hard)

theorem gaussian_decaying {ε : ℝ} (hε : 0<ε) (lε : ε<1)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (VSearch PlanarGaussian.law (fraction ε)) :=
  (voronoi_search_hard_iff (HardnessTheorems.fraction_pos ε)).2
    (HardnessTheorems.gaussian_decaying hε lε hard)

theorem np_eq_p_of_solver {R : Relation} (hard : SearchHard R) (solver : Machine)
    (solves : ∀ q,(∃ r,R q r) → R q (execute solver q []).val) : NativeNP=NativeP :=
  Set.Subset.antisymm (fun L h=>mem_nativeP_iff.2 (decide_of_solver hard solver solves L h))
    nativeP_subset_nativeNP

theorem gaussian_mode_solver (hard : NativeHard MachineModel.basis OneCallDecision.yes)
    (solver : Machine)
    (solves : ∀ q,(∃ r,VModeSearch PlanarGaussian.law q r) →
      VModeSearch PlanarGaussian.law q (execute solver q []).val) : NativeNP=NativeP :=
  np_eq_p_of_solver (VoronoiSearch.gaussian_voronoi_search_np_hard hard) solver solves

def VAccurate (ν : Measure ℂ) (rate : ℕ→ℝ) (p : Coded.Algorithm) : Prop :=
  ∀ {n : ℕ} (y : Fin n→GridCurves.Point),Function.Injective y →
    GenericPosition.general (Finset.univ.image y) →
    TwoThirds (fun t : Tape (p.randClock.atN (CompletionBudget.siteBits (List.ofFn y))) =>
      ∃ D : VWire,(execute p.machine (CompletionBudget.tape (List.ofFn y)) (List.ofFn t)).val=enc D ∧
        VAcceptable ν (rate n) y D)

@[irreducible] def thenBackward (m : Machine) : Machine :=
  KeepLeft.machine m (onReply backward)

theorem thenBackward_run (m : Machine) (x r : Word) :
    (execute (thenBackward m) x r).val=(execute backward (execute m x r).val []).val := by
  unfold thenBackward
  rw [KeepLeft.exact_result,onReply_ok]

def delaunayOf (p : Coded.Algorithm) : Coded.Algorithm :=
  ⟨thenBackward p.machine,p.randClock⟩

theorem delaunayOf_run (p : Coded.Algorithm) (x r : Word) :
    (execute (delaunayOf p).machine x r).val=(execute backward (execute p.machine x r).val []).val :=
  thenBackward_run p.machine x r

theorem delaunayOf_randClock (p : Coded.Algorithm) : (delaunayOf p).randClock=p.randClock := rfl

theorem deterministic_delaunayOf {p : Coded.Algorithm} (det : Deterministic p) :
    Deterministic (delaunayOf p) := fun n=>by
  rw [Deterministic] at det
  rw [delaunayOf_randClock]
  exact det n

private theorem transport {n m : ℕ} (e : n=m) {A B : List Bool → Prop} (imp : ∀ r,A r → B r)
    (h : TwoThirds (fun t : Tape n=>A (List.ofFn t))) : TwoThirds (fun t : Tape m=>B (List.ofFn t)) := by
  subst e
  exact h.mono (fun t=>imp _)

theorem coins_delaunayOf (p : Coded.Algorithm) (xs : List GridCurves.Point) :
    p.randClock.atN (CompletionBudget.siteBits xs)=coins (Coded.solver (delaunayOf p)) xs := by
  unfold coins
  rfl

theorem accurate_delaunayOf {ν : Measure ℂ} {rate : ℕ→ℝ} {p : Coded.Algorithm}
    (h : VAccurate ν rate p) : Accurate ν rate (Coded.solver (delaunayOf p)) := by
  intro n y inj gen
  refine transport (coins_delaunayOf p (List.ofFn y))
    (A:=fun r=>∃ D : VWire,(execute p.machine (CompletionBudget.tape (List.ofFn y)) r).val=enc D ∧
      VAcceptable ν (rate n) y D)
    (B:=fun r=>∃ fs : List Face,((Coded.solver (delaunayOf p)).execute (List.ofFn y) r).val=some fs ∧
      ∃ T : Reduction.Faces n,Relative.qualifies ν y (rate n) T ∧
        faceSet fs=T.map (DecoderFaces.carry (DecoderOracle.number n)) ∧
        (fs.map DecoderBits.set).Nodup) ?_ (h y inj gen)
  rintro r ⟨D,out,T,qual,wd,nd⟩
  obtain ⟨parse,verts,labs⟩:=VoronoiMachine.backward_faces D
  refine ⟨D.1.map fval,?_,T,(VoronoiType.qualifies_iff ν y _ T).1 qual,?_,?_⟩
  · rw [Coded.output_val,delaunayOf_run,out]
    exact parse
  · rw [verts,wd]
    rfl
  · rw [labs]
    exact nd

theorem guarantee_delaunayOf {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ→ℝ}
    (hr : ∀ n,0≤rate n) {p : Coded.Algorithm} (h : VAccurate ν rate p) :
    RandomizedGuarantee.Guarantee ν rate (delaunayOf p) :=
  (RandomizedGuarantee.guarantee_iff ν rate hr _).2 (accurate_delaunayOf h)

theorem approximates_delaunayOf {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ→ℝ}
    (hr : ∀ n,0≤rate n) {p : Coded.Algorithm} (det : Deterministic p) (h : VAccurate ν rate p) :
    Approximates ν rate (delaunayOf p) :=
  (approximates_iff_guarantee ν rate (deterministic_delaunayOf det)).2 (guarantee_delaunayOf hr h)

private theorem fraction_nonneg (ε : ℝ) (n : ℕ) : 0≤fraction ε n :=
  (HardnessTheorems.fraction_pos ε n).le

theorem radial_np_eq_rp (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,VAccurate ν (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,VAccurate ν (fraction ε) p → NativeNP=NativeRP) :=
  ⟨fun _ hc lc p h=>RandomizedCollapse.constant_np_eq_rp ν hm pos upper radial density tail hc lc
      (delaunayOf p) (guarantee_delaunayOf (fun _=>hc.le) h) hard,
    fun _ hε lε p h=>RandomizedCollapse.decaying_np_eq_rp ν hm pos upper radial density tail hε lε
      (delaunayOf p) (guarantee_delaunayOf (fraction_nonneg _) h) hard⟩

theorem radial_np_eq_p (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ}
    (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → VAccurate ν (fun _=>c) p → NativeNP=NativeP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p → VAccurate ν (fraction ε) p → NativeNP=NativeP) :=
  ⟨fun _ hc lc p det h=>DeterministicTheorems.constant_np_eq_p ν hm pos upper radial density
      tail hc lc (delaunayOf p) (deterministic_delaunayOf det)
      (approximates_delaunayOf (fun _=>hc.le) det h) hard,
    fun _ hε lε p det h=>DeterministicTheorems.decaying_np_eq_p ν hm pos upper radial density
      tail hε lε (delaunayOf p) (deterministic_delaunayOf det)
      (approximates_delaunayOf (fraction_nonneg _) det h) hard⟩

theorem gaussian_collapses (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,VAccurate PlanarGaussian.law (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,VAccurate PlanarGaussian.law (fraction ε) p → NativeNP=NativeRP) ∧
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p →
      VAccurate PlanarGaussian.law (fun _=>c) p → NativeNP=NativeP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p →
      VAccurate PlanarGaussian.law (fraction ε) p → NativeNP=NativeP) :=
  let r:=radial_np_eq_rp PlanarGaussian.law PlanarGaussian.measurable_density
    PlanarGaussian.density_nonneg PlanarGaussian.density_bound PlanarGaussian.radial
    PlanarGaussian.law_eq_withDensity PlanarGaussian.tail hard
  let d:=radial_np_eq_p PlanarGaussian.law PlanarGaussian.measurable_density
    PlanarGaussian.density_nonneg PlanarGaussian.density_bound PlanarGaussian.radial
    PlanarGaussian.law_eq_withDensity PlanarGaussian.tail hard
  ⟨r.1,r.2,d.1,d.2⟩

theorem elliptic_collapses (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (rot : RotationInvariant ν) {f : ℝ→ℝ} (mf : Measurable f) (nonneg : ∀ x,0≤f x) {G : ℝ}
    (cap : ∀ x,f x≤G) (pdf : projection ν=volume.withDensity (fun x=>ENNReal.ofReal (f x)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm))
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,VAccurate (ν.map M) (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,VAccurate (ν.map M) (fraction ε) p → NativeNP=NativeRP) ∧
    (∀ c : ℝ,0<c → c≤1 → ∀ p,Deterministic p → VAccurate (ν.map M) (fun _=>c) p → NativeNP=NativeP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,Deterministic p →
      VAccurate (ν.map M) (fraction ε) p → NativeNP=NativeP) := by
  have : IsProbabilityMeasure (ν.map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance
  obtain ⟨rc,rd⟩:=EllipticRandomized.randomized M ν rot mf nonneg cap pdf tail hard
  obtain ⟨dc,dd,-⟩:=DeterministicTheorems.elliptic_np_eq_p M ν rot mf nonneg cap pdf tail hard
  exact ⟨fun c hc lc p h=>rc c hc lc _ (guarantee_delaunayOf (fun _=>hc.le) h),
    fun ε hε lε p h=>rd ε hε lε _ (guarantee_delaunayOf (fraction_nonneg _) h),
    fun c hc lc p det h=>dc c hc lc _ (deterministic_delaunayOf det)
      (approximates_delaunayOf (fun _=>hc.le) det h),
    fun ε hε lε p det h=>dd ε hε lε _ (deterministic_delaunayOf det)
      (approximates_delaunayOf (fraction_nonneg _) det h)⟩

end MostLikelyDelaunay.ComplementsVoronoi
