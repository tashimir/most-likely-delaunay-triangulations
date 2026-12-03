-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.SingleGuardPrepared
import MostLikelyDelaunay.GeometryMarkedProgram
import MostLikelyDelaunay.RadialCorrectness

set_option maxHeartbeats 2200000
namespace MostLikelyDelaunay.SingleGuard
open SingleSchedule CandidateTemplate Reduction Enumerated
open GridEdgeListProducer GridSparseLabels SingleConstruction MeasureTheory
open GeometryMarked GeometryFieldCost GeometryMarkedProgram
open FaceCost FaceCost.Code

attribute [local irreducible] Enumerated.table SingleGuard.sigma
  SingleSchedule.bound SingleSchedule.tolerance SingleSchedule.index GridSparseLabels.names

def geometric {raw : List Arc} (A : Template raw) (F : Constants) : RadialCorrectness.Instance :=
  let cap:=bound F raw
  let s:=SingleSchedule.index F raw
  let τ:=tolerance F A
  let σ:=sigma raw cap s τ
  ⟨(sites raw cap).length,fun i=>GenericCentres.rescale σ (cent A cap s τ i),SingleConcreteChart.answer A (List.finRange (table cap).length)⟩

theorem nonempty_correct {raw : List Arc} (A : Template raw) (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length) : RadialCorrectness.Correct ν raw (geometric A F) := by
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

private theorem map_indexed (xs : List GridCurves.Point) (marks : List Mark) (σ : ℚ)
    (off : Fin xs.length→GridCurves.Point)
    (eq : ∀ i,lookup (marks.map (fun m => row m.1 m.2)) (xs.get i)=off i) :
    GeometryFieldCost.code.val (xs,marks,σ)=List.ofFn (SiteMotion.shifted xs off σ) := by
  rw [GeometryFieldCost.evaluated]
  apply List.ext_getElem
  · simp
  · intro i h k
    let j : Fin xs.length:=⟨i,by simpa using h⟩
    simp only [List.getElem_map,List.getElem_ofFn,SiteMotion.shifted]
    simpa only [List.get_eq_getElem,j] using congrArg (fun a : GridCurves.Point => xs.get j+σ • a) (eq j)

attribute [local irreducible] CompletionTheorem.output Separate.records marks

private theorem marked_shifted {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap s : ℕ) (τ : ℚ) :
    GeometryFieldCost.code.val
      (Enumerated.sites raw cap,marks A cap,SingleGuard.sigma raw cap s τ)=
      List.ofFn (SingleGuard.shifted A cap s τ) := by
  unfold SingleGuard.shifted
  exact map_indexed (Enumerated.sites raw cap) (marks A cap) (SingleGuard.sigma raw cap s τ)
    (SingleGuard.off A cap) (by unfold SingleGuard.off; exact entry (cap:=cap) A)

theorem coordinates {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap s : ℕ) (τ : ℚ) :
    let σ:=SingleGuard.sigma raw cap s τ
    let cent:=SingleGuard.cent A cap s τ
    program.val ((Enumerated.sites raw cap,marks A cap,σ),τ) =
      List.ofFn (fun i => ((cent i).1/σ,(cent i).2/σ)) := by
  intro σ cent
  calc _ = StabilityJitterBits.code.val (GeometryFieldCost.code.val (Enumerated.sites raw cap,marks A cap,σ),σ,τ) := rfl
       _ = StabilityJitterBits.code.val (List.ofFn (SingleGuard.shifted A cap s τ),σ,τ) :=
         congrArg (fun xs : List GridCurves.Point => StabilityJitterBits.code.val (xs,σ,τ)) (marked_shifted A cap s τ)
       _ = _ := StabilityJitterBits.indexed (SingleGuard.shifted A cap s τ) σ τ

end MostLikelyDelaunay.SingleGuard
