-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RouteOrder

namespace MostLikelyDelaunay.RouteOrder

open BarOutline RouteWalk RouteBoundary RouteInduced RouteGeometry

theorem along_segment {a b p q : Grid} (ax : Aligned a b) (edge : RouteSegments.edge (segment a b) p q) :
    (p∈stroke a b ∧ q=move a b p) ∨ (p∈stroke b a ∧ q=move b a p) := by
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b; obtain ⟨i,j⟩ := p; obtain ⟨k,l⟩ := q
  by_cases hx : x=u
  · subst u
    simp only [segment,↓reduceIte,RouteSegments.edge,RouteSegments.lies,RouteSegments.transverse,
      adjacent] at edge
    simp only [vertical,move,↓reduceIte,Prod.mk.injEq]
    split_ifs <;> omega
  · have hx' := Ne.symm hx
    have hy : y=v := ax.resolve_left hx
    subst v
    simp only [segment,hx,↓reduceIte,RouteSegments.edge,RouteSegments.lies,RouteSegments.transverse,
      adjacent] at edge
    simp only [horizontal,move,hx,hx',↓reduceIte,Prod.mk.injEq]
    split_ifs <;> omega

theorem step_exists {rev : Bool} {ss : List (Grid×Grid)} {p : Grid}
    (hit : p∈pieces rev ss) : ∃ q, step rev ss p q := by
  obtain ⟨xy,hxy,hp⟩ := List.mem_flatMap.mp hit
  exact ⟨_,xy,hxy,hp,rfl⟩

theorem membership (b : BarOutline.Bar) (p : Grid) (rev : Bool) :
    p∈pieces rev (nodes (start b) (targets b)) ↔ p∈boundary b := by
  rw [as_walk]; cases rev
  · rw [walk_pieces]
  · have pc := path_count (aligned b) p
    rw [closed] at pc
    simp only [List.count_cons] at pc
    rw [← List.count_pos_iff,← List.count_pos_iff]
    omega

theorem directions {b : BarOutline.Bar} (ev : EvenBar b) {p q : Grid} (hp : p∈boundary b)
    (hq : q∈boundary b) (adj : adjacent p q) :
    forward (start b) (targets b) p q ∨ backward (start b) (targets b) p q := by
  obtain ⟨xy,hxy,edge⟩ := (no_chords ev hp hq).mp adj
  rcases along_segment (path_nodes (aligned b) xy hxy) edge with h|h
  · exact .inl ⟨xy,hxy,h⟩
  · exact .inr ⟨xy,hxy,h⟩

theorem at_most_two {b : BarOutline.Bar} (h : WellFormed b) (ev : EvenBar b) {p : Grid} (hp : p∈boundary b) :
    ∃ u v : Grid, forward (start b) (targets b) p u ∧ backward (start b) (targets b) p v ∧
    ∀ q∈boundary b, adjacent p q → q=u ∨ q=v := by
  obtain ⟨u,hu⟩ := step_exists ((membership b p false).mpr hp)
  obtain ⟨v,hv⟩ := step_exists ((membership b p true).mpr hp)
  refine ⟨u,v,hu,hv,fun q hq hadj => ?_⟩
  rcases directions ev hp hq hadj with hq|hq
  · exact .inl (functional (unique_pieces h false) hq hu)
  · exact .inr (functional (unique_pieces h true) hq hv)

end MostLikelyDelaunay.RouteOrder
