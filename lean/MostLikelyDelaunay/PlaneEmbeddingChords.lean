-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingTree

namespace MostLikelyDelaunay.PlaneEmbeddingChords

open PlaneEmbeddingXor PlaneEmbeddingTree

def inside (a b z : ℕ) : Bool := decide ((a<z ∧ z<b) ∨ (b<z ∧ z<a))

private theorem between_comparisons (a b z : ℕ) (az : a≠z) (bz : b≠z) :
    inside a b z=xor (decide (a<z)) (decide (b<z)) := by
  by_cases ac : a<z <;> by_cases bc : b<z <;> simp [inside,ac,bc] <;> omega

abbrev Chord (t : PlaneEmbeddingTree.Tree n) := Leaf t × Leaf t

def separate {t : PlaneEmbeddingTree.Tree n} (e f : Chord t) : Prop :=
  e.1≠f.1 ∧ e.2≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.2

def alternates (t : PlaneEmbeddingTree.Tree n) (x : Row n) (e f : Chord t) : Bool :=
  let p := position x t
  xor (inside (p e.1) (p e.2) (p f.1)) (inside (p e.1) (p e.2) (p f.2))

def equation (t : PlaneEmbeddingTree.Tree n) (e f : Chord t) : Row n :=
  plus n (plus n (pairRow t e.1 f.1) (pairRow t e.2 f.1))
    (plus n (pairRow t e.1 f.2) (pairRow t e.2 f.2))

theorem equation_correct (t : PlaneEmbeddingTree.Tree n) (x : Row n) (e f : Chord t) (h : separate e f) :
    eval n (equation t e f) x=alternates t x e f := by
  obtain ⟨a,b,c,d⟩ := h
  have inj := position_injective x t
  simp only [equation,alternates,eval_plus,eval_pair]
  rw [between_comparisons _ _ _ (inj.ne a) (inj.ne b),
    between_comparisons _ _ _ (inj.ne c) (inj.ne d)]

def matrix (t : PlaneEmbeddingTree.Tree n) : List (Chord t) → List (Row n)
  | [] => []
  | e::es => es.map (equation t e) ++ matrix t es

theorem matrix_size (t : PlaneEmbeddingTree.Tree n) (es : List (Chord t)) :
    2*(matrix t es).length=es.length*(es.length-1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [matrix,List.length_append,List.length_map,List.length_cons,Nat.add_sub_cancel]
    cases h : es.length <;> simp [h] at ih ⊢ <;> first | exact ih | nlinarith

theorem matrix_correct (t : PlaneEmbeddingTree.Tree n) (x : Row n) (es : List (Chord t)) (sep : es.Pairwise separate) :
    satisfies n (matrix t es) x ↔ es.Pairwise (fun e f => alternates t x e f=false) := by
  induction es with
  | nil => simp [matrix,satisfies]
  | cons e es ih =>
    obtain ⟨here,later⟩ := List.pairwise_cons.mp sep
    rw [List.pairwise_cons,←ih later]
    simp only [matrix,satisfies,List.mem_append,List.mem_map]
    constructor
    · intro ok
      refine ⟨fun f hf => ?_,fun r rh => ok r (.inr rh)⟩
      rw [←equation_correct _ _ _ _ (here f hf)]
      exact ok _ (.inl ⟨f,hf,rfl⟩)
    · rintro ⟨head,tail⟩ r (⟨f,hf,rfl⟩ | hr)
      · rw [equation_correct _ _ _ _ (here f hf)]
        exact head f hf
      · exact tail r hr

theorem compute_rotations (t : PlaneEmbeddingTree.Tree n) (es : List (Chord t)) (sep : es.Pairwise separate)
    (possible : ∃ x, es.Pairwise (fun e f => alternates t x e f=false)) :
    es.Pairwise (fun e f => alternates t (solve n (matrix t es)).val e f=false) := by
  apply (matrix_correct t _ es sep).mp
  apply solves
  obtain ⟨x,hx⟩ := possible
  exact ⟨x,(matrix_correct t x es sep).mpr hx⟩

theorem solve_cost (t : PlaneEmbeddingTree.Tree n) (es : List (Chord t)) :
    (solve n (matrix t es)).cost≤32*(n+1)^2*(es.length+1)^2 := by
  have h := matrix_size t es
  have b : (matrix t es).length+1 ≤ (es.length+1)^2 := by
    have small := Nat.mul_le_mul_left es.length (Nat.sub_le es.length 1)
    nlinarith
  exact (polynomial n _).trans (Nat.mul_le_mul_left _ b)

end MostLikelyDelaunay.PlaneEmbeddingChords
