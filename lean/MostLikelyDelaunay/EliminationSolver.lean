-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationSolverLayout
import MostLikelyDelaunay.EliminationBackNative
import MostLikelyDelaunay.PlaneEmbeddingRotationBits

namespace MostLikelyDelaunay.EliminationSolver
open WordMachine PlaneEmbeddingXor
open EliminationRows (wire vars)
open EliminationPivot (matrix)
open EliminationDescent (wireState stepWord width pivots)

def down := Iterate.machine EliminationDescent.machine width

theorem descend (n : ℕ) (rs : List (Row n)) (h : List Word) :
    ∃ rr : List (Row 0),
      (execute down (wireState n rs h) (List.replicate n true)).val=wireState 0 rr (pivots n rs h) := by
  let x:=wireState n rs h
  let r:=List.replicate n true
  have cap (j : ℕ) (hj : j≤r.length) :
      (stepWord^[j] x).length≤width.atN (x.length+r.length) := by
    simpa only [r,List.length_replicate,x] using
      EliminationDescent.iterated_width n rs h j (by simpa only [r,List.length_replicate] using hj)
  have execution:=Iterate.exact_iterate EliminationDescent.machine width x r cap
  change (execute down x r).val=stepWord^[r.length] x at execution
  rw [show r.length=n from List.length_replicate] at execution
  obtain ⟨rr,last⟩:=EliminationDescent.terminal n rs h
  exact ⟨rr,execution.trans last⟩

def machine := EliminationSolverLayout.machine down EliminationBackNative.machine

theorem exact_solve (n : ℕ) (rs : List (Row n)) :
    (execute machine (matrix n rs) (List.replicate n true)).val=wire n (solve n rs).val := by
  obtain ⟨rr,done⟩:=descend n rs []
  exact (EliminationSolverLayout.run down _ n rs rr (pivots n rs []) _ done
    (EliminationBackNative.exact_back n rs [])).trans (EliminationBack.wire_solution n rs).symm

theorem time : ∃ c d : ℕ, ∀ (n : ℕ) (rs : List (Row n)),
    (execute machine (matrix n rs) (List.replicate n true)).cost ≤
      c*(rs.length*(2*(n+1)+1)+n+1)^d := by
  obtain ⟨c,d,b⟩:=WordMachine.cost machine
  refine ⟨c,d,fun n rs=>?_⟩
  have raw:=b (matrix n rs) (List.replicate n true)
  rw [EliminationDescent.matrix_length,List.length_replicate] at raw
  omega

theorem solves_satisfiable (n : ℕ) (rs : List (Row n)) (possible : ∃ x, satisfies n rs x) :
    ∃ x, (execute machine (matrix n rs) (List.replicate n true)).val=wire n x ∧ satisfies n rs x :=
  ⟨(solve n rs).val,exact_solve n rs,solves n rs possible⟩

open PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingInput PlaneEmbeddingForest GridForest

theorem retained_component {n : ℕ} (es : Edges (Fin n)) (v : Fin n) (P : Component n)
    (present : (blocks es)[v]=some P) :
    let rs:=PlaneEmbeddingChords.matrix (rooted P) (terminalPairs P es v)
    ∃ x : Row (n+1), (PlaneEmbeddingRotationBits.retained es v).val=some (P,x) ∧
      (execute machine (EliminationPivot.matrix (n+1) rs) (List.replicate (n+1) true)).val=
        wire (n+1) x := by
  dsimp only
  refine ⟨_,?_,exact_solve _ _⟩
  rw [PlaneEmbeddingRotationBits.retained_value,present]
  rfl

theorem nonalternating {n : ℕ} (t : PlaneEmbeddingTree.Tree n) (cs : List (Chord t))
    (separateEnds : cs.Pairwise separate) (possible : ∃ x,cs.Pairwise (fun e f=>alternates t x e f=false)) :
    let rs:=PlaneEmbeddingChords.matrix t cs
    ∃ x, (execute machine (EliminationPivot.matrix n rs) (List.replicate n true)).val=wire n x ∧
      cs.Pairwise (fun e f=>alternates t x e f=false) :=
  ⟨_,exact_solve n _,compute_rotations t cs separateEnds possible⟩

end MostLikelyDelaunay.EliminationSolver
