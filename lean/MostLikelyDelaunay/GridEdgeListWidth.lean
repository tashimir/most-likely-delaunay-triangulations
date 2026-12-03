-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridEdgeListSound
import MostLikelyDelaunay.PlaneEmbeddingSize

namespace MostLikelyDelaunay.GridEdgeListProducer

open PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingChords PlaneEmbeddingTree
open PlaneEmbeddingSplice PlaneEmbeddingXor GridInsertion PlaneLayoutGrid GridRealizer BitArithmeticWords

private theorem branch_rows (x : Row (n+1)) (p : ℕ) (b : Branch (Fin n) (Port n)) :
    (orders x p b).length=(vertices b).card ∧ (arcRows (orders x p b)).length=3*(vertices b).card := by
  induction b generalizing p with
  | tip => simp [orders,vertices,arcRows]
  | node v l r il ir =>
    obtain ⟨ll,le⟩ := il v.val
    obtain ⟨rl,re⟩ := ir v.val
    simp [arcRows] at le re
    simp [orders,vertices,arcRows,List.flatMap_append,ll,rl,apply_ite,List.length_append]
    split <;> simp <;> omega

theorem rotation_size (es : List (Port n)) (root : Fin n) {rs} (h : rotation es root=some rs) :
    rs.length≤n ∧ (arcRows rs).length=3*rs.length := by
  unfold rotation at h
  cases hp : (blocks es)[root] with
  | none => simp [hp] at h
  | some P =>
    simp [hp] at h
    subst rs
    let x := (solve _ (matrix (rooted P) (terminalPairs P es root))).val
    obtain ⟨l,le⟩ := branch_rows x (peer P.2) P.1
    obtain ⟨r,re⟩ := branch_rows x (peer P.1) P.2
    have cap := PlaneEmbeddingSize.component_size _ _ _ hp
    have bounds : (vertices P.1).card + (vertices P.2).card≤n := by simpa [nodes] using cap
    dsimp [x] at l r le re
    simp [arcRows] at le re
    simp only [arcRows,List.flatMap_append,List.length_append]
    simp [List.length_flatMap] at *
    omega

theorem collar_size (n : ℕ) (rs : Rotation) (d : Arc) (nr : rs.length≤n)
    (ne : (arcRows rs).length=3*rs.length) : (collar n rs d).1.length≤7*n := by
  have aux (face : Arc → ℕ) : (nodesOf n rs (arcRows rs) face).length≤7*n := by
    unfold nodesOf
    simp only [List.length_append,List.length_map]
    have cap := (List.dedup_sublist ((arcRows rs).map face)).length_le
    rw [List.length_map] at cap
    omega
  exact aux _

private theorem word_bound (k i j : ℕ) : (coordinate k i j).val < 2^(word k) :=
  (ripple_digits true (word k) _ _ 1 (by decide)).1

private theorem table_bound (k : ℕ) (xs : List RankRow) (p : Coord) (h : p∈(table k xs).val) :
    p.1<2^(word k) ∧ p.2<2^(word k) := by
  induction xs with
  | nil => simp [table] at h
  | cons row xs ih =>
    obtain rfl|mem := List.mem_cons.mp h
    · exact ⟨word_bound ..,word_bound ..⟩
    · exact ih mem

private theorem removal_bound (n : ℕ) (d : Arc) (active : List ℕ) (steps : List (Step ℕ)) {p}
    (member : p∈fromRemovals n d active steps) :
    p.2.1<2^(word active.length) ∧ p.2.2<2^(word active.length) := by
  apply table_bound
  exact (List.of_mem_zip (List.mem_filter.mp member).1).2

def maxLocal (n : ℕ) := 2^(14*n+3)

theorem component_bound (es : List (Port n)) (v : Fin n) {rs ps}
    (hr : rotation es v=some rs) (hc : component n rs=some ps) {p} (hi : p∈ps) :
    p.2.1<maxLocal n ∧ p.2.2<maxLocal n := by
  obtain ⟨nr,ne⟩ := rotation_size _ _ hr
  unfold component at hc
  cases hd : (arcRows rs).head? with
  | none => simp [hd] at hc
  | some d =>
    rw [hd] at hc
    simp only at hc
    let z := collar n rs d
    change ((GridContourPeeling.peel d.1 d.2 z.2.1 z.1.length z.1 [d.1,z.2.2,d.2]).bind
      fun out => some (fromRemovals n d z.1 out.steps)) = some ps at hc
    cases ht : GridContourPeeling.peel d.1 d.2 z.2.1 z.1.length z.1 [d.1,z.2.2,d.2] with
    | none => simp [ht] at hc
    | some out =>
      rw [ht] at hc
      cases Option.some.inj hc
      obtain ⟨x,y⟩ := removal_bound _ _ _ _ hi
      have size : z.1.length≤7*n := collar_size n rs d nr ne
      have bound : word z.1.length≤14*n+3 := by unfold word; omega
      exact ⟨x.trans_le (Nat.pow_le_pow_right (by decide) bound),y.trans_le (Nat.pow_le_pow_right (by decide) bound)⟩

end MostLikelyDelaunay.GridEdgeListProducer
