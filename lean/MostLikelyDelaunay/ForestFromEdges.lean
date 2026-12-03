-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestInputTape
import MostLikelyDelaunay.ForestSplit

namespace MostLikelyDelaunay.ForestFromEdges
open WordMachine GridEdgeListProducer CompileUnary
open ForestWalk (tape)
open ForestSplitStep (output)
open GridForest

def vertex (v : Fin n) := tally v.val
theorem vertex_injective (n : ℕ) : Function.Injective (@vertex n) := by
  intro a b h
  apply Fin.ext
  simpa only [vertex,tally,List.length_replicate] using congrArg List.length h

theorem finite_tape {n : ℕ} (es : Edges (Fin n)) :
    tape tally (rawLabels es)=tape vertex es := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    change CompilePair.pairWord _ (tape tally (rawLabels es))=CompilePair.pairWord _ (tape vertex es)
    rw [ih]
    rfl

def machine := Compose.machine FrontBatch.compactEdges
  (Compose.machine ForestInputTape.machine ForestSplit.machine)

theorem from_edges (x : Word) :
    let raw:=(ClassesEncoding.decode x).val.1
    (execute machine x []).val=output vertex (PlaneEmbeddingKeys.split (GridSparseLabels.encoded raw)).val := by
  let raw:=(ClassesEncoding.decode x).val.1
  let es:=GridSparseLabels.encoded raw
  have labels : (GridSparseLabelBits.compress raw).val.2=rawLabels es := by rw [(GridSparseLabelBits.compressed raw).1]
  have input : (execute FrontBatch.compactEdges x []).val=ForestInputTape.input (rawLabels es) := by
    rw [FrontBatch.compact_arcs]
    change ForestInputTape.input (GridSparseLabelBits.compress raw).val.2=_
    rw [labels]
  rw [machine,Compose.exact_result,Compose.exact_result,input,ForestInputTape.exact_tape,
    finite_tape,ForestSplit.finite_split vertex (vertex_injective _)]

private def target (raw : List Arc) :=
  output vertex (PlaneEmbeddingKeys.split (GridSparseLabels.encoded raw)).val

theorem canonical (raw : List Arc) (k : ℕ) :
    (execute machine (ClassesEncoding.encode raw k) []).val=target raw :=
  (from_edges _).trans (congrArg (fun v : List Arc × ℕ => target v.1)
    (ClassesEncoding.round_trip raw k))

theorem spanning_partition (raw : List Arc) (k : ℕ) :
    let es:=GridSparseLabels.encoded raw
    ∃ p : Output (Fin (GridSparseLabels.names raw).length),
      (execute machine (ClassesEncoding.encode raw k) []).val=output vertex p ∧
      Forest p.tree ∧ (∀ u v, Reach p.tree u v ↔ Reach es u v) ∧ (p.tree++p.chords).Perm es := by
  let es:=GridSparseLabels.encoded raw
  refine ⟨splitEdges es,?_,(GridForest.correct es).1,GridForest.spanning es,GridForest.partition es⟩
  exact (canonical raw k).trans (congrArg (output vertex) (PlaneEmbeddingKeys.split_spec es).1)

private theorem unary_time (m : Machine) : ∃ c d : ℕ, ∀ w : Word,
    (execute m w []).val.length+(execute m w []).cost≤c*(w.length+1)^d := by
  obtain ⟨c,d,bound⟩:=WordMachine.cost m
  exact ⟨c,d,fun w=>by simpa only [List.length_nil,Nat.add_zero] using bound w []⟩

theorem bit_polynomial : ∃ c d : ℕ, ∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤c*(w.length+1)^d :=
  unary_time machine

end MostLikelyDelaunay.ForestFromEdges
