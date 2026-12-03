-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.GuardedCompletion

namespace MostLikelyDelaunay.ExactCells

open GridCurves ProtectedCells VoronoiSegment GuardedCompletion

theorem protected_disk (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (empty : ∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c)
    {c : Point} (hc : c ∈ cs.toFinset) :
    let T := run ps cs
    EmptyDisk T (realPoint c) 1 ∧
      FaceBoxes.sites T (realPoint c,1) = ps.toFinset.filter (fun x => sq x c = 1) := by
  intro T
  obtain ⟨incl,_,_,retained,_⟩ := GuardedCompletion.complete ps cs sep empty
  have previous {x : Point} (hx : x ∈ T) (inside : sq x c ≤ 1) : x ∈ ps.toFinset := by
    have mem : x ∈ T.filter (fun x => sq x c ≤ 1) := Finset.mem_filter.mpr ⟨hx,inside⟩
    rw [retained c hc] at mem
    exact (Finset.mem_filter.mp mem).1
  have castSq (x : Point) : distanceSq x (realPoint c) = (sq x c : ℝ) := FaceCatalogue.real_distance x c
  constructor
  · intro x hx
    rw [castSq]
    by_cases h : sq x c ≤ 1
    · exact_mod_cast empty c hc x (previous hx h)
    · exact_mod_cast (le_of_lt (lt_of_not_ge h))
  · ext x
    simp only [FaceBoxes.sites,Finset.mem_filter,castSq]
    constructor
    · rintro ⟨hx,h⟩
      have on : sq x c = 1 := by exact_mod_cast h
      exact ⟨previous hx on.le,on⟩
    · rintro ⟨hx,on⟩
      exact ⟨incl hx,by exact_mod_cast on⟩

theorem empty_four_iff (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (empty : ∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c)
    (four : ∀ c ∈ cs.toFinset, (ps.toFinset.filter (fun x => sq x c = 1)).card = 4)
    (o : Center) (r : ℝ) :
    let T := run ps cs
    (EmptyDisk T o r ∧ 4 ≤ (FaceBoxes.sites T (o,r)).card) ↔
      FaceBoxes.kept (cs.toFinset.image realPoint) o r := by
  constructor
  · rintro ⟨emptyFinal,size⟩
    exact (GuardedCompletion.complete ps cs sep empty).2.2.2.2 o r emptyFinal size
  · rintro ⟨hc,rfl⟩
    obtain ⟨c,member,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨vacant,sites⟩ := protected_disk ps cs sep empty member
    exact ⟨vacant,by rw [sites,four c member]⟩

end MostLikelyDelaunay.ExactCells
