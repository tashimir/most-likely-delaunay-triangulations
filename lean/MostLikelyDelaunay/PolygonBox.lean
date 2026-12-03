-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.BoxTransport
import MostLikelyDelaunay.FaceSeed

namespace MostLikelyDelaunay.PolygonBox

open GridCurves CompletionBoxes ProtectedCells VoronoiSegment

def carry (cs vs : List Point) (b : Box) : Box :=
  match (FaceWitness.pairs cs vs).find? (FaceWitness.accept cs b.centre) with
  | none => b
  | some (c,v) => BoxTransport.move b v (FaceRay.time cs c b.centre v)

theorem centre (cs vs : List Point) (b : Box) :
    (carry cs vs b).centre = FaceWitness.pick cs vs b.centre := by
  unfold carry FaceWitness.pick
  cases (FaceWitness.pairs cs vs).find? (FaceWitness.accept cs b.centre) <;> rfl

theorem inside (cs vs : List Point) (b : Box)
    (pos : 0 < b.radius)
    (safe : ∀ x, b.contains x → realPoint x ∈ interior (FaceSites.face vs.toFinset))
    (fresh : RationalGridInsertion.Fresh (FaceHub.anchors vs.toFinset cs.toFinset) b.centre)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v) :
    0 < (carry cs vs b).radius ∧ ∀ x, (carry cs vs b).contains x →
      realPoint x ∈ interior (FaceSites.face vs.toFinset) := by
  unfold carry
  cases found : (FaceWitness.pairs cs vs).find? (FaceWitness.accept cs b.centre) with
  | none => exact ⟨pos,safe⟩
  | some cv =>
    obtain ⟨c,v⟩ := cv
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨c',hc',inRow⟩ := List.mem_flatMap.mp mem
    obtain ⟨v',hv',eq⟩ := List.mem_map.mp inRow
    have both : (c',v') = (c,v) := eq
    cases both
    have hc := List.mem_toFinset.mpr hc'
    have hv := List.mem_toFinset.mpr hv'
    have checked : FaceWitness.accept cs b.centre (c,v) = true := List.find?_some found
    simp only [FaceWitness.accept,decide_eq_true_eq] at checked
    obtain ⟨t0,t1,_⟩ := FaceRay.time_spec cs c b.centre v hc sep checked.1 checked.2
      (fun d hd _ ne => FaceHub.transverse fresh hv hc hd ne)
    exact BoxTransport.keeps_face hv pos safe t0 t1

def fromTriple (cs vs : List Point) (a b c : Point) :=
  let h := FaceHub.choose vs.toFinset cs.toFinset a b c
  let base := RationalClearance.makeBox h (FaceHub.sides a b c)
  BoxTransport.trim (carry cs vs base) (FaceRay.guards cs)

def build (cs vs : List Point) : Box :=
  match FaceSeed.triangle? vs with
  | none => ⟨(0,0),0⟩
  | some (a,b,c) => fromTriple cs vs a b c

theorem build_spec (cs vs : List Point) (S : Finset Point) (sub : vs.toFinset ⊆ S)
    (four : 4 ≤ vs.toFinset.card) (o : Center) (r : ℝ)
    (onCircle : ∀ v ∈ vs.toFinset, distanceSq v o = r)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (boundary : ∀ d ∈ cs.toFinset, ∀ p ∈ S, sq p d ≤ 1 → sq p d = 1)
    (bad : ∀ d ∈ cs.toFinset, ¬(o = realPoint d ∧ r = 1)) :
    0 < (build cs vs).radius ∧ ∀ x, (build cs vs).contains x →
      realPoint x ∈ interior (FaceSites.face vs.toFinset) ∧ distanceSq x o < r ∧
      ∀ d ∈ cs.toFinset, 1 < sq x d := by
  obtain ⟨⟨a,b,c⟩,found,ha,hb,hc,ccw⟩ := FaceSeed.triangle_spec vs (by omega) onCircle
  simp only [build,found]
  let h := FaceHub.choose vs.toFinset cs.toFinset a b c
  let base := RationalClearance.makeBox h (FaceHub.sides a b c)
  let moved := carry cs vs base
  obtain ⟨positive,safe⟩ := FaceHub.hub_box cs.toFinset ha hb hc ccw
  obtain ⟨pos,interiorBox⟩ := inside cs vs base positive safe
    (FaceHub.select_of_ccw cs.toFinset ha hb hc ccw).2 sep
  obtain ⟨_,_,free⟩ := FaceWitness.witness_spec cs vs ha hb hc ccw S sub four o r onCircle sep boundary bad
  have eq : moved.centre = FaceWitness.witness cs vs a b c := centre cs vs base
  have strict (g) (hg : g ∈ FaceRay.guards cs) : 0 < RationalClearance.value g moved.centre := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hg
    change 0 < sq moved.centre d - 1
    exact sub_pos.mpr (eq.symm ▸ free d (List.mem_toFinset.mpr hd))
  obtain ⟨smaller,cert⟩ := BoxTransport.trim_spec moved _ pos strict
  refine ⟨smaller,?_⟩
  intro x hx
  obtain ⟨inMoved,guards⟩ := cert x hx
  have fx := interiorBox x inMoved
  refine ⟨fx,FaceSites.inside_disk _ o r onCircle fx,?_⟩
  intro d hd
  exact sub_pos.mp (guards (.outsideDisk d 1) (List.mem_map.mpr ⟨d,List.mem_toFinset.mp hd,rfl⟩))

end MostLikelyDelaunay.PolygonBox
