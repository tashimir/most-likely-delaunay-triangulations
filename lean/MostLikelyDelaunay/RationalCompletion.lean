-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCatalogue
import MostLikelyDelaunay.PolygonBox

namespace MostLikelyDelaunay.RationalCompletion

open GridCurves ProtectedCells CompletionBoxes FaceCatalogue VoronoiSegment

def vertices (ps : List Point) (d : Circle) : List Point :=
  ps.filter (fun x => decide (sq x d.1 = d.2))

theorem vertices_spec (ps : List Point) (d : Circle) :
    (vertices ps d).toFinset = onCircle ps.toFinset d := by
  ext x
  simp only [vertices,onCircle,List.mem_toFinset,List.mem_filter,Finset.mem_filter,decide_eq_true_eq]
  rfl

def boxes (ps cs : List Point) : List Box :=
  (catalogue ps cs).map fun d => PolygonBox.build cs (vertices ps d)

def run (ps cs : List Point) : Finset Point :=
  finish ps.toFinset (boxes ps cs)

private theorem box_spec (ps cs : List Point) (d : Circle) (hd : d ∈ catalogue ps cs)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (boundary : ∀ c ∈ cs.toFinset, ∀ p ∈ ps.toFinset, sq p c ≤ 1 → sq p c = 1) :
    let b := PolygonBox.build cs (vertices ps d)
    0 < b.radius ∧ ∀ x, b.contains x → realPoint x ∈ interior (FaceSites.face ps.toFinset) ∧
      distanceSq x (toReal d).1 < (toReal d).2 ∧ ∀ c∈cs.toFinset, 1 < sq x c := by
  let vs := vertices ps d
  have good := (mem_iff ps cs d).mp hd
  have target := (qualifies_iff ps.toFinset cs.toFinset d).mp good
  have sub : vs.toFinset ⊆ ps.toFinset := (vertices_spec ps d).symm ▸ Finset.filter_subset _ _
  have four : 4 ≤ vs.toFinset.card := (vertices_spec ps d).symm ▸ good.2.1
  have onFace (p : Point) (hp : p∈vs.toFinset) : distanceSq p (toReal d).1 = (toReal d).2 := by
    have hp' : p ∈ onCircle ps.toFinset d := vertices_spec ps d ▸ hp
    have h : RationalClearance.distSq d.1 p = d.2 := (Finset.mem_filter.mp hp').2
    change distanceSq p (realPoint d.1) = (d.2:ℝ)
    rw [real_distance,h]
  have bad (c) (hc : c ∈ cs.toFinset) : ¬((toReal d).1 = realPoint c ∧ (toReal d).2 = 1) := by
    rintro ⟨eq,unit⟩
    exact target.2.2 ⟨eq ▸ Finset.mem_image_of_mem realPoint hc,unit⟩
  obtain ⟨pos,spec⟩ := PolygonBox.build_spec cs vs ps.toFinset sub four (toReal d).1 (toReal d).2
    onFace sep boundary bad
  refine ⟨pos,?_⟩
  intro x hx
  obtain ⟨hface,hit,clear⟩ := spec x hx
  exact ⟨interior_mono (convexHull_mono (Set.image_mono sub)) hface,hit,clear⟩

theorem new_interior (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (boundary : ∀ c ∈ cs.toFinset, ∀ p ∈ ps.toFinset, sq p c ≤ 1 → sq p c = 1) :
    ∀ x ∈ run ps cs, x ∉ ps.toFinset → realPoint x ∈ interior (FaceSites.face ps.toFinset) := by
  let S := ps.toFinset
  let K := (realPoint '' (S : Set Point)) ∪ interior (FaceSites.face S)
  have pos (b) (hb : b ∈ boxes ps cs) : 0 < b.radius := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    exact (box_spec ps cs d hd sep boundary).1
  have safe (b) (hb : b ∈ boxes ps cs) (x) (hx : b.contains x) : realPoint x ∈ K := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    exact Or.inr (((box_spec ps cs d hd sep boundary).2 x hx).1)
  intro x hx new
  have result := FaceBoxes.finish_in_hull S (boxes ps cs) (K := K)
    (fun y hy => Or.inl ⟨y,hy,rfl⟩) pos safe x hx
  rcases result with ⟨y,hy,eq⟩ | inside
  · exact False.elim (new (FaceCatalogue.point_injective eq ▸ hy))
  · exact inside

theorem complete (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (boundary : ∀ c ∈ cs.toFinset, ∀ p ∈ ps.toFinset, sq p c ≤ 1 → sq p c = 1) :
    let T := run ps cs
    ps.toFinset ⊆ T ∧ T.card = ps.toFinset.card + (catalogue ps cs).length ∧
      (catalogue ps cs).length ≤ ps.toFinset.card.choose 3 ∧ FaceSites.face T = FaceSites.face ps.toFinset ∧
      (∀ c∈cs.toFinset, T.filter (fun x => sq x c ≤ 1) = ps.toFinset.filter (fun x => sq x c ≤ 1)) ∧
      ∀ o r, EmptyDisk T o r → 4 ≤ (FaceBoxes.sites T (o,r)).card →
        FaceBoxes.kept (cs.toFinset.image realPoint) o r := by
  let S := ps.toFinset
  let C := cs.toFinset
  let bs := boxes ps cs
  let keep := FaceBoxes.kept (C.image realPoint)
  let regions := fun c : {c // c ∈ C} => fun x : Point => sq x c.val ≤ 1
  have fromBox (b) (hb : b ∈ bs) :
      ∃ d ∈ catalogue ps cs, PolygonBox.build cs (vertices ps d) = b := List.mem_map.mp hb
  have positive : ∀ b∈bs, 0 < b.radius := by
    intro b hb; obtain ⟨d,hd,rfl⟩ := fromBox b hb; exact (box_spec ps cs d hd sep boundary).1
  have clear : ∀ b∈bs, ∀ x, b.contains x → ∀ c, ¬regions c x := by
    intro b hb x hx c; obtain ⟨d,hd,rfl⟩ := fromBox b hb
    exact not_le_of_gt (((box_spec ps cs d hd sep boundary).2 x hx).2.2 c.val c.property)
  have cover : ∀ o r, EmptyDisk S o r → 4 ≤ (FaceBoxes.sites S (o,r)).card → ¬keep o r →
      ∃ b∈bs, ∀ x, b.contains x → distanceSq x o < r := by
    intro o r he hs hu
    obtain ⟨d,hd,eq⟩ := (real_iff ps cs (o,r)).mp ⟨he,hs,hu⟩
    refine ⟨_,List.mem_map.mpr ⟨d,hd,rfl⟩,?_⟩
    intro x hx
    have hit := ((box_spec ps cs d hd sep boundary).2 x hx).2.1
    rwa [eq] at hit
  obtain ⟨incl,count,preserve,last⟩ := CompletionBoxes.complete regions keep S bs positive clear cover
  have hull : FaceSites.face (finish S bs) ⊆ FaceSites.face S := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨x,hx,rfl⟩
    apply FaceBoxes.finish_in_hull S bs (K := FaceSites.face S) _ positive _ x hx
    · exact fun y hy => subset_convexHull ℝ _ ⟨y,hy,rfl⟩
    · intro b hb y hy; obtain ⟨d,hd,rfl⟩ := fromBox b hb
      exact interior_subset (((box_spec ps cs d hd sep boundary).2 y hy).1)
  have len : bs.length = (catalogue ps cs).length := List.length_map ..
  exact ⟨incl,count.trans (congrArg (S.card+·) len),length_bound ps cs,
    Set.Subset.antisymm hull (convexHull_mono (Set.image_mono incl)),fun c hc => preserve ⟨c,hc⟩,last⟩

end MostLikelyDelaunay.RationalCompletion
