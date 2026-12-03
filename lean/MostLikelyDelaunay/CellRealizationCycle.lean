-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationVisibility
import MostLikelyDelaunay.RouteRanked
import Mathlib.Data.List.Range

namespace MostLikelyDelaunay.CellRealization

open BarOutline RouteGeometry RouteWalk RouteInduced RouteOrder

theorem boundary_degree {b : BarOutline.Bar} (well : RouteBoundary.WellFormed b)
    (ev : EvenBar b) {p : Grid} (hp : p∈boundary b) : degree (boundary b) p≤2 := by
  obtain ⟨u,v,_,_,near⟩ := at_most_two well ev hp
  have subset : (neighborDirs (boundary b) p).image (next p) ⊆ {u,v} := by
    intro q h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    simpa using near _ (mem_neighborDirs.mp hd) (next_adjacent p d)
  have card := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ (direction_inj p), neighbor_degree] at card
  exact card.trans (Finset.card_le_two ..)

theorem ranked_degree {n m} (D : OrthogonalVisibility.Bars n m) (ok : OrthogonalVisibility.Clear D) :
    ∀ z∈VisibilityOutline.centres D, degree (VisibilityOutline.centres D) z≤3 :=
  layout_degree D ok (fun i _ hz => boundary_degree (OutlineValidity.actual_sides D ok i) (RouteRanked.even D i) hz)

private theorem axis_walk {a b : ℤ} (f : ℤ → Grid)
    (adj : ∀ x y : ℤ, x+1=y ∨ y+1=x → adjacent (f x) (f y)) :
    ∃ tail, (axis a b).map f ++ [f b] = f a::tail ∧
      ((axis a b).map f ++ [f b]).IsChain adjacent := by
  let n := (b-a).natAbs
  let coord (i : ℕ) : ℤ := if a≤b then a+(i:ℤ) else a-(i:ℤ)
  have last : coord n=b := by unfold coord n; split <;> omega
  have first : coord 0=a := by simp [coord]
  have full : (axis a b).map f ++ [f b] = (List.range (n+1)).map (f ∘ coord) := by
    change ((List.range n).map coord).map f ++ [f b] = _
    simp [List.range_succ,List.map_map,Function.comp_def,last]
  rw [full]
  refine ⟨(List.range n).map (fun i => f (coord (i+1))),?_,?_⟩
  · rw [List.range_succ_eq_map]
    simp [Function.comp_def,first]
  · rw [List.isChain_map,List.isChain_range_succ]
    intro i _
    apply adj
    unfold coord
    split <;> simp <;> omega

private theorem stroke_walk {a b : Grid} (ax : Aligned a b) :
    ∃ tail, stroke a b ++ [b]=a::tail ∧ (stroke a b ++ [b]).IsChain adjacent := by
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b
  by_cases hx : x=u
  · subst u
    simpa only [stroke,↓reduceIte] using axis_walk (a:=y) (b:=v) (fun yy => (x,yy)) (by intro i j h; unfold adjacent; dsimp; omega)
  · have hy : y=v := ax.resolve_left hx
    subst v
    simpa only [stroke,hx,↓reduceIte] using
      axis_walk (a:=x) (b:=u) (fun xx => (xx,y)) (by intro i j h; unfold adjacent; dsimp; omega)

private theorem full_walk {xs : List Grid} {a : Grid} (ax : path Aligned a xs) :
    ∃ tail, walk a xs ++ [finish a xs]=a::tail ∧ (walk a xs ++ [finish a xs]).IsChain adjacent := by
  induction xs generalizing a with
  | nil => exact ⟨[],rfl,.singleton _⟩
  | cons b bs ih =>
    obtain ⟨tail,h,chain⟩ := ih ax.2
    obtain ⟨front,h',edge⟩ := stroke_walk ax.1
    change ∃ rest, (stroke a b ++ walk b bs) ++ [finish b bs]=a::rest ∧ _
    simp only [List.append_assoc,h]
    refine ⟨front++tail,?_,?_⟩
    · calc
        stroke a b ++ b :: tail = (stroke a b ++ [b]) ++ tail := by simp
        _ = a :: (front ++ tail) := by rw [h']; rfl
    · simp only [walk,finish,List.append_assoc,h]
      exact List.isChain_split.mpr ⟨edge,h ▸ chain⟩

theorem closed_boundary (b : BarOutline.Bar) :
    ∃ rest, boundary b ++ [start b]=start b::rest ∧ (boundary b ++ [start b]).IsChain adjacent := by
  rw [RouteBoundary.as_walk]
  simpa only [closed] using full_walk (aligned b)

end MostLikelyDelaunay.CellRealization
