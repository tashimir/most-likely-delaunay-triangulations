-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingInput
import Mathlib.Data.Multiset.Fintype

namespace MostLikelyDelaunay.PlaneEmbeddingSize

open PlaneEmbeddingSplice PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingTree GridForest

private theorem seed_nodes (es : Edges (Fin n)) (v : Fin n) : nodes (seed es v)={v} := by
  unfold seed
  split <;> rfl

private theorem key_join (es : Edges (Fin n)) (e : Port n) (apart : ¬Reach es e.1 e.2) (v : Fin n) :
    key (e::es) v=rename (key es e.1) (key es e.2) (key es v) := by
  have diff : key es e.1 ≠ key es e.2 := fun eq => apart (((correct es).2.2 ..).mp eq)
  simp only [key,splitEdges,show representative (splitEdges es).rules e.1≠representative (splitEdges es).rules e.2 from diff,
    ite_false,representative]

theorem vertices_exact (whole tree : Edges (Fin n)) (F : Forest tree)
    (v : Fin n) (P : Component n) (H : (build (seed whole) tree)[v]=some P) (u : Fin n) :
    (nodes P).count u=if key tree u=key tree v then 1 else 0 := by
  induction F generalizing v P with
  | nil =>
    simp [build] at H
    subst P
    by_cases eq : u=v
    · subst v; simp [seed_nodes,key,splitEdges,representative]
    · simp [seed_nodes,key,splitEdges,representative,eq]
  | join e es acyc apart ih =>
    let f := key es
    have hne : f e.1≠f e.2 := fun eq => apart (((correct es).2.2 ..).mp eq)
    by_cases take : f v=f e.1 ∨ f v=f e.2
    · simp [build] at H
      have decided : key es v=key es e.1 ∨ key es v=key es e.2 := take
      rw [ite_eq_left decided] at H
      cases l : (build (seed whole) es)[e.1.val] with
      | none => simp [l] at H
      | some L =>
        cases r : (build (seed whole) es)[e.2.val] with
        | none => simp [l,r] at H
        | some R =>
          have j : join e e.swap L R=some P := by simpa [l,r] using H
          rw [(join_spec _ _ _ _ _ j).2,Multiset.count_add,ih _ _ l,ih _ _ r,key_join _ _ apart,key_join _ _ apart]
          change (if f u=f e.1 then 1 else 0)+(if f u=f e.2 then 1 else 0)=
            if rename (f e.1) (f e.2) (f u)=rename (f e.1) (f e.2) (f v) then 1 else 0
          simp only [rename_eq]
          split <;> split <;> split <;> grind
    · have decided : ¬(key es v=key es e.1 ∨ key es v=key es e.2) := take
      simp [build,decided] at H
      rw [ih _ _ H,key_join _ _ apart,key_join _ _ apart]
      simp only [rename_eq]
      change (if f u = f v then 1 else 0) = (if f u=f v ∨ f u=f e.1 ∧ f v=f e.2 ∨ f u=f e.2 ∧ f v=f e.1 then 1 else 0)
      split <;> split <;> grind

theorem no_duplicated_vertices (es : Edges (Fin n)) (v : Fin n) (P : Component n)
    (H : (blocks es)[v]=some P) : (nodes P).Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro u
  rw [vertices_exact _ _ (correct es).1 v P H u]
  split <;> decide

theorem component_size (es : Edges (Fin n)) (v : Fin n) (P : Component n)
    (H : (blocks es)[v]=some P) : (nodes P).card≤n := by
  have b := no_duplicated_vertices es v P H
  let s : Finset (Fin n) := ⟨nodes P,b⟩
  have bound := Finset.card_le_univ s
  simpa [s] using bound

private theorem branch_size (l : Branch (Fin n) D) : size (shape l)=(vertices l).card+1 := by
  induction l with
  | tip _ => rfl
  | node v a b iha ihb => simp [shape,size,vertices,iha,ihb]; omega

theorem bound (es : Edges (Fin n)) (v : Fin n) (P : Component n)
    (H : (blocks es)[v]=some P) : size (rooted P) ≤ n+2 := by
  have lim := component_size es v P H
  simp only [rooted,size,branch_size]
  simp only [nodes,Multiset.card_add] at lim
  omega

end MostLikelyDelaunay.PlaneEmbeddingSize
