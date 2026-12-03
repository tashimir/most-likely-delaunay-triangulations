-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ProbReduction
import MostLikelyDelaunay.RepeatedGuard
import MostLikelyDelaunay.RepeatedConcreteChart

set_option maxHeartbeats 2000000
namespace MostLikelyDelaunay.ProbSemantic
open MeasureTheory SingleSchedule GeomTemplate GeomTable RepeatedGuard
open Reduction SingleConstruction GridEdgeListProducer GridSparseLabels
open ProbMode
open scoped InnerProductSpace

attribute [local irreducible] GeomTable.table GeomTable.sites RepeatedGuard.sigma
  SingleSchedule.bound ProbSchedule.tolerance ProbSchedule.index GridSparseLabels.names

def geometric {raw : List Arc} (F : Constants) (A : Template raw) (code : ℕ) (c : ℚ) : RadialCorrectness.Instance :=
  let s:=ProbSchedule.index F raw code
  let τ:=ProbSchedule.tolerance F A code c
  let σ:=sigma raw code s τ
  ⟨(sites raw code).length,fun i=>GenericCentres.rescale σ (cent A code s τ i),
    RepeatedConcreteChart.answer A (List.finRange (table code).length)⟩

def Correct (ν : Measure ℂ) (raw : List Arc) (rate : ℝ) (Q : RadialCorrectness.Instance) : Prop :=
  Function.Injective Q.centres ∧ GenericPosition.general (Finset.univ.image Q.centres) ∧
  ∀ T, Qualified (Measure.pi (fun _ : Fin Q.n => ν)) rate (observed Q.centres) T →
    Original.maximum raw (Q.decode T)

theorem nonempty_correct {raw : List Arc} (F : Constants) (A : Template raw) (r : ℕ) (c : ℚ)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length)
    (hc : 0<c) (hc1 : c≤1) (reps : Real.log (1/(c:ℝ))+4≤(r:ℝ)*(beta F raw:ℝ)) :
    Correct ν raw (c:ℝ) (geometric F A (key (bound F raw) r) c) := by
  classical
  let code:=key (bound F raw) r
  let s:=ProbSchedule.index F raw code
  let τ:=ProbSchedule.tolerance F A code c
  let σ:=sigma raw code s τ
  obtain ⟨hb,clip,b,good⟩:=V.block raw A deg sim v
  let b₀:=copyIdx (bound F raw) r ⟨0,ProbSchedule.reps_pos hc hc1 reps⟩ b
  obtain ⟨ht,one,_⟩:=ProbSchedule.budgets A F code c ν μ V law tail ac v b₀ hb clip hc hc1
  have pos:=positive raw code s τ
  have generic:=StabilityJitter.unit_spec (σ:=σ) (τ:=τ) (shifted A code s τ) pos ht
  refine ⟨generic.1,generic.2.1,?_⟩
  intro T qualified
  rw [show (geometric F A code c).decode T=ProbReduction.decode A code T from
       RepeatedConcreteChart.answer_eq (cap:=code) A (List.finRange (table code).length) T]
  refine ProbReduction.assemble A F r c ν μ V law tail ac deg sim v hc hc1 reps σ pos
    (cent A code s τ) ?_ (metric A (cap:=code) (s:=s) (τ:=τ) ht one)
      (tested A (cap:=code) (s:=s) (τ:=τ) ht one) T qualified
  intro x _ smallSites
  apply keep A (cap:=code) (s:=s) (τ:=τ) ht one (fun i : smallSites=>i.val) x
  intro i
  exact le_of_not_gt ((@Finset.mem_filter _ (fun j => x j∉large s) (Classical.decPred _) Finset.univ i.val).mp i.property).2

end MostLikelyDelaunay.ProbSemantic
