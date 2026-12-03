-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.VisibilityOutline

namespace MostLikelyDelaunay.RoutingInput

open OrthogonalVisibility VisibilityOutline

abbrev Edges (n m : ℕ) := Fin m → Fin n × Fin n

def Cubic {n m : ℕ} (G : Edges n m) :=
  ∀ v, (ends (fun e => (G e).1) v).length + (ends (fun e => (G e).2) v).length = 3

def Represents {n m : ℕ} (D : Bars n m) (G : Edges n m) : Prop :=
  ∀ e, (D.low e = (G e).1 ∧ D.high e = (G e).2) ∨
       (D.low e = (G e).2 ∧ D.high e = (G e).1)

theorem degree_preserved {n m : ℕ} {G : Edges n m} {D : Bars n m}
    (same : Represents D G) (cubic : Cubic G) : DegreeThree D := by
  intro v
  have h (es : List (Fin m)) :
      (es.filter (fun e => decide (D.high e=v))).length + (es.filter (fun e => decide (D.low e=v))).length =
      (es.filter (fun e => decide ((G e).1=v))).length + (es.filter (fun e => decide ((G e).2=v))).length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rcases same e with ⟨a,b⟩|⟨a,b⟩ <;>
        by_cases x : (G e).1=v <;> by_cases y : (G e).2=v <;>
        simp only [List.filter_cons,a,b,x,y,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega
  exact (h (List.finRange m)).trans (cubic v)

theorem count_from_graph {n m : ℕ} {G : Edges n m} {D : Bars n m} (same : Represents D G) (cubic : Cubic G) :
    (VisibilityOutline.centres D).length ≤ 96643*(n+1)^3 := cubic_output D (degree_preserved same cubic)

end MostLikelyDelaunay.RoutingInput
