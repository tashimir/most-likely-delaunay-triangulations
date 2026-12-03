-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RouteArrows
import MostLikelyDelaunay.OutlineValidity

namespace MostLikelyDelaunay.RouteRanked

open OrthogonalVisibility VisibilityOutline BarOutline RouteBoundary RouteInduced RouteOrder

theorem even_arm {n m : ℕ} (D : Bars n m) (e : Fin m) : RouteWalk.EvenPoint (armOf D e) := by
  simp only [RouteWalk.EvenPoint,armOf,RouteGeometry.mid,corridor,level,column]
  push_cast; omega

theorem even {n m : ℕ} (D : Bars n m) (v : Fin n) : EvenBar (outline D v) := by
  unfold EvenBar
  constructor
  · simp only [outline,left]; push_cast; omega
  constructor
  · simp only [outline,right]; push_cast; omega
  constructor
  · simp only [outline,level]; push_cast; omega
  constructor <;> intro a ha <;> simp only [outline,List.mem_mergeSort,List.mem_map] at ha <;>
    obtain ⟨e,_,rfl⟩ := ha <;> exact even_arm D e

theorem nodup {n m : ℕ} (D : Bars n m) (ok : Clear D) (v : Fin n) : (boundary (outline D v)).Nodup :=
  simple (OutlineValidity.actual_sides D ok v)

theorem degree_two_bound {n m : ℕ} (D : Bars n m) (ok : Clear D) (v : Fin n) {p : Grid}
    (hp : p∈boundary (outline D v)) :
    let b := outline D v
    ∃ u w : Grid, forward (start b) (targets b) p u ∧ backward (start b) (targets b) p w ∧
      ∀ q∈boundary b, RouteGeometry.adjacent p q → q=u ∨ q=w :=
  at_most_two (OutlineValidity.actual_sides D ok v) (even D v) hp

end MostLikelyDelaunay.RouteRanked
