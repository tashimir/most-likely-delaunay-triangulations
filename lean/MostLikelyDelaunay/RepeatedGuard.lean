-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.Marked
import MostLikelyDelaunay.RepeatedGuardPrepared
import MostLikelyDelaunay.GeometryMarkedProgram
import MostLikelyDelaunay.RadialCorrectness

set_option maxHeartbeats 2200000
namespace MostLikelyDelaunay.RepeatedGuard
open SingleSchedule GeomTemplate Reduction GeomTable
open GridEdgeListProducer GridSparseLabels SingleConstruction MeasureTheory
open Marked GeometryFieldCost GeometryMarkedProgram
open FaceCost FaceCost.Code

attribute [local irreducible] GeomTable.table RepeatedGuard.sigma
  SingleSchedule.bound SingleSchedule.tolerance SingleSchedule.index GridSparseLabels.names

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
      (GeomTable.sites raw cap,marks A cap,RepeatedGuard.sigma raw cap s τ)=
      List.ofFn (RepeatedGuard.shifted A cap s τ) := by
  unfold RepeatedGuard.shifted
  exact map_indexed (GeomTable.sites raw cap) (marks A cap) (RepeatedGuard.sigma raw cap s τ)
    (RepeatedGuard.off A cap) (by unfold RepeatedGuard.off; exact entry (cap:=cap) A)

theorem coordinates {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap s : ℕ) (τ : ℚ) :
    let σ:=RepeatedGuard.sigma raw cap s τ
    let cent:=RepeatedGuard.cent A cap s τ
    program.val ((GeomTable.sites raw cap,marks A cap,σ),τ) =
      List.ofFn (fun i => ((cent i).1/σ,(cent i).2/σ)) := by
  intro σ cent
  calc _ = StabilityJitterBits.code.val (GeometryFieldCost.code.val (GeomTable.sites raw cap,marks A cap,σ),σ,τ) := rfl
       _ = StabilityJitterBits.code.val (List.ofFn (RepeatedGuard.shifted A cap s τ),σ,τ) :=
         congrArg (fun xs : List GridCurves.Point => StabilityJitterBits.code.val (xs,σ,τ)) (marked_shifted A cap s τ)
       _ = _ := StabilityJitterBits.indexed (RepeatedGuard.shifted A cap s τ) σ τ

end MostLikelyDelaunay.RepeatedGuard
