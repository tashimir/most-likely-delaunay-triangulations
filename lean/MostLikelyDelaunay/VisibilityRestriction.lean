-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RoutingInput

namespace MostLikelyDelaunay.VisibilityRestriction

open OrthogonalVisibility RoutingInput

def restrict {n m N M : ℕ} (aug : Bars N M) (vertex : Fin n → Fin N) (edge : Fin m → Fin M)
    (lo hi : Fin m → Fin n) : Bars n m where
  left v := aug.left (vertex v)
  right v := aug.right (vertex v)
  level v := aug.level (vertex v)
  column e := aug.column (edge e)
  low := lo
  high := hi

theorem clear_restriction {n m N M : ℕ} (aug : Bars N M) (ok : Clear aug)
    (vertex : Fin n → Fin N) (inj : Function.Injective vertex) (edge : Fin m → Fin M)
    (lo hi : Fin m → Fin n) (endsLow : ∀ e, vertex (lo e)=aug.low (edge e))
    (endsHigh : ∀ e, vertex (hi e)=aug.high (edge e)) : Clear (restrict aug vertex edge lo hi) := by
  constructor
  · intro v; exact ok.order _
  · intro e; change aug.level (vertex (lo e))<aug.level (vertex (hi e))
    rw [endsLow,endsHigh]; exact ok.upwards _
  · intro e; change aug.left (vertex (lo e))≤_ ∧ _≤aug.right (vertex (lo e))
    rw [endsLow]; exact ok.lowerHits _
  · intro e; change aug.left (vertex (hi e))≤_ ∧ _≤aug.right (vertex (hi e))
    rw [endsHigh]; exact ok.upperHits _
  · intro e v hl hh first last
    apply ok.avoids (edge e) (vertex v)
    · rw [←endsLow]; exact fun eq => hl (inj eq)
    · rw [←endsHigh]; exact fun eq => hh (inj eq)
    · rw [←endsLow]; exact first
    · rw [←endsHigh]; exact last

end MostLikelyDelaunay.VisibilityRestriction
