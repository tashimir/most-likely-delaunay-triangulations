-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryMarked
import MostLikelyDelaunay.Prepared
import MostLikelyDelaunay.StabilityJitterBits

set_option maxHeartbeats 200000

namespace MostLikelyDelaunay.GeometryMarkedProgram
open CandidateTemplate GeometryMarked GeometryFieldCost
open FaceCost FaceCost.Code

abbrev Data := Input × ℚ

def program : Code Data (List GridCurves.Point) :=
  compose StabilityJitterBits.code (pair (compose GeometryFieldCost.code fstC)
    (pair (right (right fstC)) sndC))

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

attribute [local irreducible] CompletionTheorem.output Separate.records marks Prepared.sigma Prepared.off

theorem shifted {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap s : ℕ) (τ : ℚ) :
    GeometryFieldCost.code.val
      (Enumerated.sites raw cap,marks A cap,Prepared.sigma raw cap s τ)=
      List.ofFn (Prepared.shifted A cap s τ) := by
  unfold Prepared.shifted
  exact map_indexed (Enumerated.sites raw cap) (marks A cap) (Prepared.sigma raw cap s τ)
    (Prepared.off A cap) (by unfold Prepared.off; exact entry (cap:=cap) A)

theorem evaluated {raw : List GridEdgeListProducer.Arc} (A : Template raw) (cap s : ℕ) (τ : ℚ) :
    let σ:=Prepared.sigma raw cap s τ
    let cent:=Prepared.cent A cap s τ
    program.val ((Enumerated.sites raw cap,marks A cap,σ),τ) =
      List.ofFn (fun i => ((cent i).1/σ,(cent i).2/σ)) := by
  intro σ cent
  calc _ = StabilityJitterBits.code.val (GeometryFieldCost.code.val (Enumerated.sites raw cap,marks A cap,σ),σ,τ) := rfl
       _ = StabilityJitterBits.code.val (List.ofFn (Prepared.shifted A cap s τ),σ,τ) :=
         congrArg (fun xs : List GridCurves.Point => StabilityJitterBits.code.val (xs,σ,τ)) (shifted A cap s τ)
       _ = _ := StabilityJitterBits.indexed (Prepared.shifted A cap s τ) σ τ

theorem polynomial : ∃ C d : ℕ,∀ input : Data,
    width (program.val input)+program.cost input≤C*(width input+1)^d := by
  obtain ⟨C,d,h⟩:=program.cap.power
  exact ⟨C,d,fun input => (program.valid input).trans (h _)⟩

end MostLikelyDelaunay.GeometryMarkedProgram
