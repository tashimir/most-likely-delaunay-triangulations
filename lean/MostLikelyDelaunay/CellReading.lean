-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryObservation
import MostLikelyDelaunay.FaceTransfer

namespace MostLikelyDelaunay.CellReading
open CellRealization GeometryLabels IncirclePolynomial LatticePacking

variable {B : Type*} [Fintype B] {Q : B→Type*} [∀ b,Fintype (Q b)]
variable {xs : List GridCurves.Point} {cells : (b : B) → Q b → Cell}

def support (chart : ∀ b q, Chart xs (cells b q)) (b : B) (q : Q b) :=
  Finset.univ.image (chart b q).vertex

omit [Fintype B] [∀ b,Fintype (Q b)] in
theorem touches (chart : ∀ b q, Chart xs (cells b q)) (b : B) (q : Q b)
    {j} (hj : j∈support chart b q) : reaches (GridCurves.realPoint (xs.get j)) (cells b q).pos := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
  rw [(chart b q).reads]
  have h:=vertices_unit (cells b q) (show site (cells b q) i∈vertices (cells b q) from List.getElem_mem ..)
  change sqdist (GridCurves.realPoint _) (LatticePacking.centre _)≤_
  have cast : sqdist (GridCurves.realPoint (site (cells b q) i)) (LatticePacking.centre (cells b q).pos)=1 := by
    dsimp [sqdist,LatticePacking.centre,GridCurves.realPoint,CellRealization.centre,VoronoiSegment.sq] at *
    exact_mod_cast h
  rw [cast]; norm_num

theorem mask (chart : ∀ b q, Chart xs (cells b q))
    (inj : Function.Injective (fun p : Sigma Q => (cells p.1 p.2).pos))
    (sep : ∀ c e : Sigma Q, c.1≠e.1 → 16≤sqdist (LatticePacking.centre (cells c.1 c.2).pos)
      (LatticePacking.centre (cells e.1 e.2).pos)) :
    (∀ j, (ObservationMask.sources (support chart) j).card≤2) ∧
    (∀ j,∀ c∈ObservationMask.sources (support chart) j,∀ e∈ObservationMask.sources (support chart) j,c.1=e.1) := by
  have reach j (c : Sigma Q) (h : c∈ObservationMask.sources (support chart) j) :=
    touches chart c.1 c.2 ((ObservationMask.mem_sources ..).1 h)
  refine ⟨fun j => at_most_two _ inj _ _ (reach j),?_⟩
  intro j c hc e he
  by_contra ne
  have near:=pair_distance (reach j c hc) (reach j e he)
  have far:=sep c e ne
  linarith

variable {Ω : Type*}
open MeasureTheory StabilityFaces

theorem unique_output {Y W : Type*} [Inhabited Y] (good : Ω → Prop) (signs : Ω→W) (faces : Ω→Y)
    (stable : ∀ x y, good x → good y → signs x=signs y → faces x=faces y) (s : W) :
    ∃ witness,∀ x,good x → signs x=s → faces x=witness := by
  classical
  by_cases h : ∃ x,good x ∧ signs x=s
  · obtain ⟨y,hy,sy⟩:=h
    exact ⟨faces y,fun x hx eq => stable x y hx hy (eq.trans sy.symm)⟩
  · exact ⟨default,fun x hx eq => (h ⟨x,hx,eq⟩).elim⟩

end MostLikelyDelaunay.CellReading
