-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.BitGridInputEmbedding

namespace MostLikelyDelaunay.WitnessFaces
open GridForest PlaneEmbeddingForest PlaneEmbeddingOrient PlaneEmbeddingOrder

variable {n f : ℕ}

def turnsB (face : Port n → Fin f) (v p a b : Fin n) : Bool :=
  face (p,v) == face (v,a) && face (a,v) == face (v,b) && face (b,v) == face (v,p)

theorem turns_of_turnsB {face : Port n → Fin f} {v p a b : Fin n} (h : turnsB face v p a b = true) :
    turns face v p a b := by
  simp only [turnsB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def rotationCheck (face : Port n → Fin f) (v : Fin n) : List (Port n) → Bool
  | [a,b,c] => turnsB face v a.2 b.2 c.2 || turnsB face v a.2 c.2 b.2
  | _ => true

theorem faceOrder_of_check (face : Port n → Fin f) (es : Edges (Fin n))
    (h : ∀ v, rotationCheck face v (atVertex es v) = true) : FaceOrder face es := by
  intro v a b c hv
  have hc := h v
  rw [hv] at hc
  simp only [rotationCheck, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact Or.inl (turns_of_turnsB hc)
  · exact Or.inr (turns_of_turnsB hc)

end MostLikelyDelaunay.WitnessFaces
