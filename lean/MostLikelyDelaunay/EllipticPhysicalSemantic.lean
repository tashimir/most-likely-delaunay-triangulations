-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ProbSemantic
import MostLikelyDelaunay.EllipticPhysicalReduction
set_option maxHeartbeats 2000000
namespace MostLikelyDelaunay.EllipticPhysicalSemantic
open MeasureTheory SingleSchedule GeomTemplate GeomTable RepeatedGuard
open Reduction SingleConstruction GridEdgeListProducer GridSparseLabels
open ProbMode
open scoped InnerProductSpace

attribute [local irreducible] GeomTable.table GeomTable.sites RepeatedGuard.sigma
  SingleSchedule.bound ProbSchedule.tolerance ProbSchedule.index GridSparseLabels.names

open ProbSemantic

theorem nonempty_correct {raw : List Arc} (F : Constants) (A : Template raw) (r : ℕ) (c : ℚ)
    (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : EllipticLaw.Valid F M ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → ν.map (fun z=>inner ℝ w z)=μ)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length)
    (hc : 0<c) (hc1 : c≤1) (reps : Real.log (1/(c:ℝ))+4≤(r:ℝ)*(beta F raw:ℝ)) :
    Correct (ν.map M) raw (c:ℝ) (geometric F A (key (bound F raw) r) c) := by
  classical
  let code:=key (bound F raw) r
  let s:=ProbSchedule.index F raw code
  let τ:=ProbSchedule.tolerance F A code c
  let σ:=sigma raw code s τ
  obtain ⟨hb,clip,b,good⟩:=V.block raw A deg sim v
  let b₀:=copyIdx (bound F raw) r ⟨0,ProbSchedule.reps_pos hc hc1 reps⟩ b
  obtain ⟨ht,one,_⟩:=EllipticPhysicalSchedule.budgets A F code c M ν μ V law v b₀ hb clip hc hc1
  have pos:=positive raw code s τ
  have generic:=StabilityJitter.unit_spec (σ:=σ) (τ:=τ) (shifted A code s τ) pos ht
  refine ⟨generic.1,generic.2.1,?_⟩
  intro T qualified
  rw [show (geometric F A code c).decode T=ProbReduction.decode A code T from
       RepeatedConcreteChart.answer_eq (cap:=code) A (List.finRange (table code).length) T]
  refine EllipticPhysicalReduction.assemble A F r c M ν μ V law deg sim v hc hc1 reps σ pos
    (cent A code s τ) ?_ (metric A (cap:=code) (s:=s) (τ:=τ) ht one)
      (tested A (cap:=code) (s:=s) (τ:=τ) ht one) T qualified
  intro x _ smallSites
  apply keep A (cap:=code) (s:=s) (τ:=τ) ht one (fun i : smallSites=>i.val) x
  intro i
  exact le_of_not_gt ((@Finset.mem_filter _ (fun j => x j∉large s) (Classical.decPred _) Finset.univ i.val).mp i.property).2

end MostLikelyDelaunay.EllipticPhysicalSemantic
