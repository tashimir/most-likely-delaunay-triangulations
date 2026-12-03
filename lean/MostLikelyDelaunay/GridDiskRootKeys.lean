-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskFromComponents

namespace MostLikelyDelaunay.GridDiskPacked
open GridForest GridEdgeListProducer PlaneEmbeddingForest

private theorem next_key (e : Port n) (es : List (Port n)) (v : Fin n) :
    key (e::es) v=rename (key es e.1) (key es e.2) (key es v) := by
  by_cases eq : key es e.1=key es e.2
  · unfold key at eq ⊢
    simp only [splitEdges,eq,ite_true,rename]
    split <;> simp_all
  · unfold key at eq ⊢
    simp only [splitEdges,eq,ite_false,representative]

theorem key_fixed (es : List (Port n)) (v : Fin n) : key es (key es v)=key es v := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    simp only [next_key]
    by_cases test : key es v=key es e.1
    · by_cases same : key es e.2=key es e.1 <;> simp [rename,test,ih,same]
    · simp [rename,test,ih]

def owner (es : List (Port n)) (v : Fin n) : Fin (roots es).length :=
  ⟨(roots es).idxOf (key es v),List.idxOf_lt_length_of_mem (by simp [roots,key_fixed])⟩

theorem key_at_owner (es : List (Port n)) (v : Fin n) : (roots es).get (owner es v)=key es v :=
  (roots es).getElem_idxOf (owner es v).isLt

theorem by_component (es : List (Port n)) (v : Fin n) (i : Fin (roots es).length) :
    key es v=key es ((roots es).get i) ↔ owner es v=i := by
  have root : key es ((roots es).get i)=(roots es).get i :=
    of_decide_eq_true (List.mem_filter.mp ((roots es).get_mem i)).2
  rw [root,←key_at_owner es v]
  exact ((List.nodup_finRange n).filter _).get_inj_iff

theorem edge_owner (es : List (Port n)) (e : Fin es.length) :
    owner es (es.get e).1=owner es (es.get e).2 := by
  have same : key es (es.get e).1=key es (es.get e).2 :=
    ((GridForest.correct es).2.2 ..).2 (.rel _ _ (es.get_mem e))
  exact Fin.ext (congrArg (roots es).idxOf same)

theorem simple_edges (es : List (Port n)) (simple : (darts es).Nodup) :
    (∀ e,(es.get e).1≠(es.get e).2) ∧ (∀ i j,i≠j → es.get i≠es.get j ∧ es.get i≠(es.get j).swap) := by
  have disj := (List.nodup_append.mp simple).2.2
  have reverse (i j : Fin es.length) : es.get i≠(es.get j).swap :=
    disj _ (es.get_mem i) _ (List.mem_map_of_mem (f:=Prod.swap) (es.get_mem j))
  refine ⟨fun e eq => reverse e e (Prod.ext eq eq.symm),?_⟩
  intro i j ne
  exact ⟨fun eq => ne ((List.nodup_append.mp simple).1.get_inj_iff.mp eq),reverse i j⟩

end MostLikelyDelaunay.GridDiskPacked
