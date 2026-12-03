-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.GenericPlacement
import MostLikelyDelaunay.GuardTriangle

namespace MostLikelyDelaunay.GuardInsertion

open GridCurves GuardTriangle RationalGridInsertion

private def middle (H : ℚ) (c : Corner) : Point :=
  (((lower H c).1+(upper H c).1)/2, ((lower H c).2+(upper H c).2)/2)

private def radius (H : ℚ) : ℚ := (H+1)/4

private theorem middle_inside {H : ℚ} (hz : 0 ≤ H) (c : Corner) (q : Point)
    (hs : InsertionBox.inside (middle H c) q (radius H)) : InBox H c (realPoint q) := by
  obtain ⟨x,y⟩ := hs
  obtain ⟨xlo,xhi⟩ := abs_lt.mp x
  obtain ⟨ylo,yhi⟩ := abs_lt.mp y
  have bounds : (lower H c).1 < q.1 ∧ q.1 < (upper H c).1 ∧
      (lower H c).2 < q.2 ∧ q.2 < (upper H c).2 := by
    cases c <;> simp only [middle,radius,lower,upper] at * <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  change ((lower H c).1 : ℝ) < (q.1 : ℝ) ∧ (q.1 : ℝ) < ((upper H c).1 : ℝ) ∧
    ((lower H c).2 : ℝ) < (q.2 : ℝ) ∧ (q.2 : ℝ) < ((upper H c).2 : ℝ)
  exact_mod_cast bounds

def pick (S : Finset Point) (H : ℚ) (c : Corner) : Point :=
  GenericPlacement.select S (middle H c) (radius H)

theorem pick_spec (S : Finset Point) {H : ℚ} (hz : 0 ≤ H) (c : Corner) :
    InBox H c (realPoint (pick S H c)) ∧ Fresh S (pick S H c) := by
  have pos : 0 < radius H := by unfold radius; linarith
  obtain ⟨hs,hf⟩ := GenericPlacement.select_spec S (middle H c) pos
  exact ⟨middle_inside hz c _ hs,hf⟩

structure Triple where
  left : Point
  right : Point
  top : Point

def build (S : Finset Point) (H : ℚ) : Triple :=
  let a := pick S H .left
  let b := pick (insert a S) H .right
  let c := pick (insert b (insert a S)) H .top
  ⟨a,b,c⟩

theorem fresh (S : Finset Point) {H : ℚ} (hz : 0 ≤ H) :
    let g := build S H
    Fresh S g.left ∧ Fresh (insert g.left S) g.right ∧
      Fresh (insert g.right (insert g.left S)) g.top := by
  exact ⟨(pick_spec _ hz _).2,(pick_spec _ hz _).2,(pick_spec _ hz _).2⟩

theorem boxes (S : Finset Point) {H : ℚ} (hz : 0 ≤ H) :
    let g := build S H
    InBox H .left (realPoint g.left) ∧ InBox H .right (realPoint g.right) ∧
      InBox H .top (realPoint g.top) := by
  exact ⟨(pick_spec _ hz _).1,(pick_spec _ hz _).1,(pick_spec _ hz _).1⟩

theorem square_inside (S : Finset Point) {H : ℚ} (hz : 0 ≤ H) :
    let g := build S H
    ∀ p : IncirclePolynomial.Point, InSquare H p →
      p ∈ interior (convexHull ℝ {realPoint g.left, realPoint g.right, realPoint g.top}) := by
  intro g p hp
  obtain ⟨a,b,c⟩ := boxes S hz
  exact interior_hull hz _ _ _ p a b c hp

theorem triangular_hull (S : Finset Point) {H : ℚ} (hz : 0 ≤ H)
    (old : ∀ p ∈ S, InSquare H (realPoint p)) :
    let g := build S H
    let G : Set IncirclePolynomial.Point := {realPoint g.left, realPoint g.right, realPoint g.top}
    convexHull ℝ ((realPoint '' (S : Set Point)) ∪ G) = convexHull ℝ G := by
  intro g G
  obtain ⟨a,b,c⟩ := boxes S hz
  exact hull_eq hz _ _ _ a b c _ (fun _ ⟨p,hp,eq⟩ => eq ▸ old p hp)

theorem cell_guards (S centres : Finset Point) :
    let H := halfWidth (S ∪ centres)
    let g := build S H
    let G : Set IncirclePolynomial.Point := {realPoint g.left, realPoint g.right, realPoint g.top}
    convexHull ℝ ((realPoint '' (S : Set Point)) ∪ G) = convexHull ℝ G ∧
      ∀ o ∈ centres, ∀ p : IncirclePolynomial.Point,
        (p.1-(o.1 : ℝ))^2+(p.2-(o.2 : ℝ))^2 ≤ 1 → p ∈ interior (convexHull ℝ G) ∧ p ∉ G := by
  intro H g G
  have hz : 0 ≤ H := (halfWidth_pos _).le
  refine ⟨triangular_hull S hz ?_,?_⟩
  · intro p hp
    apply unit_disk_covered _ (Finset.mem_union_left centres hp)
    simp [realPoint]
  · intro o ho p disk
    have cover := unit_disk_covered _ (Finset.mem_union_right S ho) p disk
    refine ⟨square_inside S hz p cover,?_⟩
    obtain ⟨a,b,c⟩ := boxes S hz
    rintro (rfl|rfl|rfl)
    · exact outside hz _ _ a cover
    · exact outside hz _ _ b cover
    · exact outside hz _ _ c cover

end MostLikelyDelaunay.GuardInsertion
