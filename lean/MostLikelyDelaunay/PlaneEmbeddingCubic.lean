-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PlaneEmbeddingInput
import MostLikelyDelaunay.RoutingInput

namespace MostLikelyDelaunay.PlaneEmbeddingCubic

open PlaneEmbeddingForest PlaneEmbeddingInput GridForest

def edgeList (G : RoutingInput.Edges n m) := (List.finRange m).map G

private theorem degree_count (G : RoutingInput.Edges n m) (v : Fin n) (l : List (Fin m)) :
    (atVertex (l.map G) v).length =
    (l.filter (fun i => decide ((G i).1=v))).length + (l.filter (fun i => decide ((G i).2=v))).length := by
  have count (l : List (Fin m)) (f : Fin m → Port n) :
      ((l.map f).filter (fun p => p.1==v)).length=(l.filter (fun i => decide ((f i).1=v))).length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases eq : (f e).1=v <;> simp [eq,ih]
  simp only [atVertex,darts,List.filter_append,List.length_append,List.map_map,count]
  rfl

theorem from_cubic (G : RoutingInput.Edges n m) (v : Fin n) (deg : RoutingInput.Cubic G)
    (simple : (darts (edgeList G)).Nodup) :
    ∃ P,(blocks (edgeList G))[v]=some P ∧
      ∀ e∈chordList (edgeList G) v, ∃ c,chord P e=some c :=
  from_edges _ _ (fun w => (degree_count G w _).trans (deg w)) simple

end MostLikelyDelaunay.PlaneEmbeddingCubic
