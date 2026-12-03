-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridForestGraph
import MostLikelyDelaunay.GridTriangularCollar

namespace MostLikelyDelaunay.GridFaceContraction

open SimpleGraph GridTriangularCollar
variable {V D F : Type*}

def walk (T : SimpleGraph V) (v : ℕ → V) : (k : ℕ) →
    (∀ i<k,T.Adj (v i) (v (i+1))) → T.Walk (v 0) (v k)
  | 0,_ => .nil
  | k+1,h => (walk T v k (fun i hi => h i (by omega))).concat (h k (Nat.lt_succ_self k))

theorem edge_list (T : SimpleGraph V) (v : ℕ → V) (k : ℕ) (h) :
    (walk T v k h).edges=(List.range k).map (fun i => s(v i,v (i+1))) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walk,SimpleGraph.Walk.edges_concat,List.range_succ,ih]

theorem leaves_forest [Fintype V] (T : SimpleGraph V) (forest : T.IsAcyclic) (v : ℕ → V)
    (turn : ∀ i,s(v i,v (i+1)) ≠ s(v (i+1),v (i+2))) :
    ∃ i<Fintype.card V, ¬T.Adj (v i) (v (i+1)) := by
  by_contra! stays
  let p := walk T v (Fintype.card V) stays
  have ep := edge_list T v (Fintype.card V) stays
  change p.edges=_ at ep
  have path : p.IsPath := by
    apply (forest.isPath_iff_isChain p).2
    rw [ep,List.isChain_iff_getElem]
    intro i hi
    simpa using turn i
  have bad := path.length_lt
  have len := congrArg List.length ep
  simp at len
  omega

variable (M : MapData D V F)

theorem face_meets_complement [Fintype V] (T : SimpleGraph V) (forest : T.IsAcyclic)
    (turn : ∀ d,s(M.tail d,M.tail (M.step d)) ≠ s(M.tail (M.step d),M.tail (M.step (M.step d))))
    (d : D) : ∃ i<Fintype.card V, let e := (M.step^[i]) d
      M.face e=M.face d ∧ ¬T.Adj (M.tail e) (M.tail (M.rev e)) := by
  let v (i : ℕ) := M.tail (M.step^[i] d)
  have hturn (i : ℕ) : s(v i,v (i+1)) ≠ s(v (i+1),v (i+2)) := by
    simpa [v,Function.iterate_succ_apply'] using turn (M.step^[i] d)
  obtain ⟨i,hi,out⟩ := leaves_forest T forest v hturn
  refine ⟨i,hi,?_,?_⟩
  · have constant (j : ℕ) : M.face (M.step^[j] d)=M.face d := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',M.next_face,ih]
    exact constant i
  · simpa [v,Function.iterate_succ_apply',M.next_tail] using out

theorem face_has_terminal [Fintype V] [DecidableEq V] (es : GridForest.Edges V)
    (recorded : ∀ d, (M.tail d,M.tail (M.rev d))∈es ∨ (M.tail (M.rev d),M.tail d)∈es)
    (turn : ∀ d,s(M.tail d,M.tail (M.step d)) ≠ s(M.tail (M.step d),M.tail (M.step (M.step d))))
    (d : D) : ∃ i<Fintype.card V, let e := (M.step^[i]) d
      M.face e=M.face d ∧ ((M.tail e,M.tail (M.rev e))∈(GridForest.splitEdges es).chords ∨
        (M.tail (M.rev e),M.tail e)∈(GridForest.splitEdges es).chords) := by
  obtain ⟨i,hi,hf,ht⟩ := face_meets_complement M _ (GridForest.spanning_forest es).1 turn d
  let e := M.step^[i] d
  refine ⟨i,hi,hf,?_⟩
  apply Or.elim (recorded e)
  · intro mem
    have h := (GridForest.partition es).mem_iff.mpr mem
    rcases List.mem_append.mp h with t|c
    · exact (ht (GridForest.adj_mem.mpr ⟨M.proper e,Or.inl t⟩)).elim
    · exact Or.inl c
  · intro mem
    have h := (GridForest.partition es).mem_iff.mpr mem
    rcases List.mem_append.mp h with t|c
    · exact (ht (GridForest.adj_mem.mpr ⟨M.proper e,Or.inr t⟩)).elim
    · exact Or.inr c

def seek (step : D → D) (keep : D → Bool) : ℕ → D → Option D
  | 0,d => if keep d then some d else none
  | k+1,d => if keep d then some d else seek step keep k (step d)

theorem seek_agrees (f g : D → D) (keep : D → Bool) (h : ∀ d, keep d=false → f d=g d)
    (k : ℕ) (d : D) : seek f keep k d=seek g keep k d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => cases eq : keep d <;> simp [seek,eq,h d,ih]

theorem successor_compression (face contour mate : D → D) (keep : D → Bool)
    (inside : ∀ d, keep d=false → face d=contour d)
    (outside : ∀ d, keep d=true → face d=contour (mate d))
    (d : D) (hd : keep d=true) (k : ℕ) :
    seek face keep k (face d)=seek contour keep k (contour (mate d)) := by
  rw [outside d hd,seek_agrees face contour keep inside]

end MostLikelyDelaunay.GridFaceContraction
