-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.Canonical
import MostLikelyDelaunay.Prepared
import MostLikelyDelaunay.Reduction
import MostLikelyDelaunay.SingleConcreteChart

set_option maxHeartbeats 2200000

namespace MostLikelyDelaunay.RadialCorrectness
open SingleSchedule CandidateTemplate Prepared Reduction Enumerated
open GridEdgeListProducer GridSparseLabels SingleConstruction MeasureTheory

attribute [local irreducible] Enumerated.table Prepared.sigma
  SingleSchedule.bound SingleSchedule.tolerance SingleSchedule.index GridSparseLabels.names

structure Instance where
  n : ℕ
  centres : Fin n → GridCurves.Point
  decode : Faces n → Finset ℕ

def Correct (ν : Measure ℂ) (raw : List Arc) (Q : Instance) : Prop :=
  Function.Injective Q.centres ∧ GenericPosition.general (Finset.univ.image Q.centres) ∧
    ∀ T, Modal ν Q.centres T → Original.maximum raw (Q.decode T)

def geometric {raw : List Arc} (A : Template raw) (F : Constants) : Instance :=
  let cap:=bound F raw
  let s:=SingleSchedule.index F raw
  let τ:=tolerance F A
  let σ:=sigma raw cap s τ
  ⟨(sites raw cap).length,fun i=>GenericCentres.rescale σ (cent A cap s τ i),SingleConcreteChart.answer A (List.finRange (table cap).length)⟩

theorem nonempty_correct {raw : List Arc} (A : Template raw) (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length) : Correct ν raw (geometric A F) := by
  classical
  let cap:=bound F raw
  let s:=SingleSchedule.index F raw
  let τ:=tolerance F A
  let σ:=sigma raw cap s τ
  obtain ⟨ht,one,_⟩:=SingleSchedule.budgets A F ν μ V law tail ac deg sim v
  have pos:=positive raw cap s τ
  have generic:=StabilityJitter.unit_spec (σ:=σ) (τ:=τ) (shifted A cap s τ) pos ht
  refine ⟨generic.1,generic.2.1,?_⟩
  intro T modal
  rw [show (geometric A F).decode T=Reduction.decode A cap T from SingleConcreteChart.answer_eq (cap:=cap) A (List.finRange (table cap).length) T]
  refine assemble A F ν μ V law tail ac deg sim v σ pos (cent A cap s τ) ?_
    (metric A (cap:=cap) (s:=s) (τ:=τ) ht one) (tested A (cap:=cap) (s:=s) (τ:=τ) ht one) T modal
  intro x _ smallSites
  apply keep A (cap:=cap) (s:=s) (τ:=τ) ht one (fun i : smallSites => i.val) x
  intro i
  exact le_of_not_gt ((@Finset.mem_filter _ (fun j => x j∉large s) (Classical.decPred _) Finset.univ i.val).mp i.property).2

def empty : Instance :=
  ⟨3,StabilityJitter.unitCenters (fun _ => (0,0)) 1 1,fun _=>∅⟩

theorem empty_correct (ν : Measure ℂ) {raw : List Arc} (h : (names raw).length=0) : Correct ν raw empty := by
  have law:=StabilityJitter.unit_spec (n:=3) (fun _=>(0,0)) (by norm_num : (0:ℚ)<1) (by norm_num : (0:ℚ)<1)
  refine ⟨law.1,law.2.1,fun _ _ => ?_⟩
  change Original.maximum raw ∅
  refine ⟨⟨by simp,by simp⟩,?_⟩
  intro U hu
  have namesNil : names raw=[] := List.length_eq_zero_iff.mp h
  have none : U=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by have h := hu.1 i hi; simp [namesNil] at h)
  simp [none]

def query (F : Constants) (raw : List Arc) (deg : Degree raw) (sim : Simple raw) (plan : Planar raw) : Instance :=
  if (names raw).length=0 then empty else geometric (Canonical.template raw deg sim plan) F

theorem every_geometric_mode (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (cap : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : Constants,∀ raw : List Arc,∀ (deg : Degree raw) (sim : Simple raw) (plan : Planar raw),
      Correct ν raw (query F raw deg sim plan) := by
  obtain ⟨F,μ,P,law,V⟩:=from_law ν hm pos cap radial density tail
  let := P
  have ac : ν≪volume := by rw [density];exact withDensity_absolutelyContinuous _ _
  refine ⟨F,fun raw deg sim plan=>?_⟩
  unfold query
  split
  · next h => exact empty_correct ν h
  · next h => exact nonempty_correct _ F ν μ V law tail ac deg sim ⟨0,Nat.pos_of_ne_zero h⟩

theorem one_call {ν : Measure ℂ} {raw : List Arc} {Q : Instance} (proof : Correct ν raw Q)
    (oracle : (n : ℕ) → (Fin n→GridCurves.Point) → Faces n)
    (promise : Modal ν Q.centres (oracle Q.n Q.centres)) :
    Original.maximum raw (Q.decode (oracle Q.n Q.centres)) := proof.2.2 _ promise

end MostLikelyDelaunay.RadialCorrectness
