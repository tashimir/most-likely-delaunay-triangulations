-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.GuardInsertion
import MostLikelyDelaunay.RationalCompletion

namespace MostLikelyDelaunay.GuardedCompletion

open GridCurves ProtectedCells VoronoiSegment

def guards (ps cs : List Point) : GuardInsertion.Triple :=
  GuardInsertion.build ps.toFinset (GuardTriangle.halfWidth (ps.toFinset ∪ cs.toFinset))

def guarded (ps cs : List Point) : List Point :=
  let g := guards ps cs
  ps ++ [g.left,g.right,g.top]

def run (ps cs : List Point) := RationalCompletion.run (guarded ps cs) cs

theorem complete (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (empty : ∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c) :
    let g := guards ps cs
    let T := run ps cs
    ps.toFinset ⊆ T ∧ 0 < orient g.left g.right g.top ∧
    FaceSites.face T = convexHull ℝ {realPoint g.left,realPoint g.right,realPoint g.top} ∧
    (∀ c ∈ cs.toFinset, T.filter (fun x => sq x c ≤ 1) = ps.toFinset.filter (fun x => sq x c ≤ 1)) ∧
    ∀ o r, EmptyDisk T o r → 4 ≤ (FaceBoxes.sites T (o,r)).card →
      FaceBoxes.kept (cs.toFinset.image realPoint) o r := by
  intro g T
  let G : Set Center := {realPoint g.left,realPoint g.right,realPoint g.top}
  obtain ⟨hull,disks⟩ := GuardInsertion.cell_guards ps.toFinset cs.toFinset
  have membership (x) : x ∈ (guarded ps cs).toFinset ↔
      x ∈ ps.toFinset ∨ x = g.left ∨ x = g.right ∨ x = g.top := by simp [guarded,g,or_comm,or_left_comm]
  have image_guard (x : Point) (h : x = g.left ∨ x = g.right ∨ x = g.top) : realPoint x ∈ G := by
    rcases h with rfl | rfl | rfl <;> simp [G]
  have old (c) (hc : c ∈ cs.toFinset) (x) (mem : x ∈ (guarded ps cs).toFinset)
      (inside : sq x c ≤ 1) : x ∈ ps.toFinset := by
    rcases (membership x).mp mem with hx | guard
    · exact hx
    · have realInside : distanceSq x (realPoint c) ≤ 1 := by
        rw [FaceCatalogue.real_distance]
        exact_mod_cast inside
      exact False.elim ((disks c hc (realPoint x) realInside).2 (image_guard x guard))
  obtain ⟨incl,_,_,same,preserve,final⟩ := RationalCompletion.complete (guarded ps cs) cs sep
    (fun c hc x hx inside => le_antisymm inside (empty c hc x (old c hc x hx inside)))
  have setEq : realPoint '' ((guarded ps cs).toFinset : Set Point) =
      realPoint '' (ps.toFinset : Set Point) ∪ G := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases (membership x).mp hx with orig | guard
      · exact Or.inl ⟨x,orig,rfl⟩
      · exact Or.inr (image_guard x guard)
    · rintro (⟨x,hx,rfl⟩ | guard)
      · exact ⟨x,(membership x).2 (Or.inl hx),rfl⟩
      · rcases guard with rfl | rfl | rfl
        · exact ⟨g.left,(membership _).2 (by simp),rfl⟩
        · exact ⟨g.right,(membership _).2 (by simp),rfl⟩
        · exact ⟨g.top,(membership _).2 (by simp),rfl⟩
  let H := GuardTriangle.halfWidth (ps.toFinset ∪ cs.toFinset)
  have hz : 0 ≤ H := (GuardTriangle.halfWidth_pos _).le
  obtain ⟨a,b,c⟩ := GuardInsertion.boxes ps.toFinset hz
  have inSquare : GuardTriangle.InSquare H (0,0) := by
    have cast : 0 ≤ (H:ℝ) := by exact_mod_cast hz
    exact ⟨by simp [cast],cast,by simp [cast],cast⟩
  have oriented := (GuardTriangle.barycentric _ _ _ (0,0) (GuardTriangle.encloses hz _ _ _ _ a b c inSquare)).1
  change 0 < IncirclePolynomial.orient (realPoint g.left) (realPoint g.right) (realPoint g.top) at oriented
  rw [orient_real] at oriented
  refine ⟨(fun x hx => incl ((membership x).2 (Or.inl hx))),by exact_mod_cast oriented,?_,?_,final⟩
  · exact same.trans (by change convexHull ℝ _ = _; rw [setEq]; exact hull)
  · intro d hd
    rw [show T = RationalCompletion.run (guarded ps cs) cs from rfl,preserve d hd]
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx,hit⟩ => ⟨old d hd x hx hit,hit⟩,
      fun ⟨hx,hit⟩ => ⟨(membership x).2 (Or.inl hx),hit⟩⟩

theorem strict_hull (ps cs : List Point)
    (sep : ∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v)
    (empty : ∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c) :
    let g := guards ps cs
    let G : Set Center := {realPoint g.left,realPoint g.right,realPoint g.top}
    ∀ x∈run ps cs, realPoint x ∉ G → realPoint x ∈ interior (convexHull ℝ G) := by
  intro g G x hx notGuard
  let H := GuardTriangle.halfWidth (ps.toFinset ∪ cs.toFinset)
  have hz : 0 ≤ H := (GuardTriangle.halfWidth_pos _).le
  obtain ⟨_,insideDisks⟩ := GuardInsertion.cell_guards ps.toFinset cs.toFinset
  have mem (p : Point) (hp : p ∈ (guarded ps cs).toFinset) : p ∈ ps ∨ realPoint p ∈ G := by
    change p ∈ (ps ++ [g.left,g.right,g.top]).toFinset at hp
    rcases List.mem_append.mp (List.mem_toFinset.mp hp) with h | h
    · exact Or.inl h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact Or.inr (by simp [G])
  have bound (c) (hc : c∈cs.toFinset) (p) (hp : p∈(guarded ps cs).toFinset)
      (hit : sq p c ≤ 1) : sq p c = 1 := by
    rcases mem p hp with orig | guard
    · exact le_antisymm hit (empty c hc p (List.mem_toFinset.mpr orig))
    · have cover : distanceSq p (realPoint c) ≤ 1 := by rw [FaceCatalogue.real_distance]; exact_mod_cast hit
      exact False.elim ((insideDisks c hc (realPoint p) cover).2 guard)
  by_cases initial : x ∈ (guarded ps cs).toFinset
  · have orig := (mem x initial).resolve_right notGuard
    apply GuardInsertion.square_inside ps.toFinset hz (realPoint x)
    apply GuardTriangle.unit_disk_covered _ (Finset.mem_union_left cs.toFinset (List.mem_toFinset.mpr orig))
    simp [realPoint]
  · have inter := RationalCompletion.new_interior (guarded ps cs) cs sep bound x hx initial
    have eq := (RationalCompletion.complete (guarded ps cs) cs sep bound).2.2.2.1
    rw [←eq] at inter
    exact (congrArg interior (complete ps cs sep empty).2.2.1) ▸ inter

end MostLikelyDelaunay.GuardedCompletion
