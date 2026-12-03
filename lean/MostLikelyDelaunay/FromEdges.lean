-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RotationAssembly
import MostLikelyDelaunay.GridSparseInputTransfer

namespace MostLikelyDelaunay.FromEdges
open WordMachine BuildCircuit GridForest PlaneEmbeddingForest PlaneEmbeddingInput
open ForestFromEdges (vertex)
open ForestWalk (tape)
open ForestSplitStep (output)
open CompilePair (pairWord)
open GridEdgeListProducer (Arc rawLabels)

def incidences := Compose.machine FrontBatch.compactEdges ForestInputTape.machine
def data := PrecisionWords.mk incidences ForestFromEdges.machine
def dataWord (es : Edges (Fin n)) := pairWord (tape vertex es) (output vertex (splitEdges es))

theorem exact_data (x : Word) :
    (execute data x []).val=dataWord (GridSparseLabels.encoded (ClassesEncoding.decode x).val.1) := by
  let raw:=(ClassesEncoding.decode x).val.1
  let es:=GridSparseLabels.encoded raw
  have arcs : (execute FrontBatch.compactEdges x []).val=ForestInputTape.input (rawLabels es) := by
    rw [FrontBatch.compact_arcs]
    change ForestInputTape.input (GridSparseLabelBits.compress raw).val.2=_
    rw [(GridSparseLabelBits.compressed raw).1]
  rw [data,PrecisionWords.mk_ok,incidences,Compose.exact_result,arcs,
     ForestInputTape.exact_tape,ForestFromEdges.finite_tape,ForestFromEdges.from_edges]
  simp only [dataWord,(PlaneEmbeddingKeys.split_spec _).1,es,raw]

theorem canonical_data (raw : List Arc) (k : ℕ) :
    (execute data (ClassesEncoding.encode raw k) []).val=dataWord (GridSparseLabels.encoded raw) :=
  (exact_data _).trans (congrArg (fun a : List Arc × ℕ=>dataWord (GridSparseLabels.encoded a.1))
    (ClassesEncoding.round_trip raw k))

private def fromInput := input.L.pair (input.R.apply data)
def machine := (fromInput.apply RotationAssembly.machine).machine

theorem from_edges (raw : List Arc) (k : ℕ) (v : Fin (GridSparseLabels.names raw).length)
    (cubic : ∀ u∈GridSparseLabels.names raw,((raw++raw.map Prod.swap).filter (fun e=>e.1==u)).length=3) :
    (execute machine (pairWord (vertex v) (ClassesEncoding.encode raw k)) []).val=
      RotationAssembly.paths (GridSparseLabels.encoded raw) v := by
  rw [machine,Wire.correct]
  simp only [fromInput,Wire.L,Wire.R,val_apply,val_pair,val_side,val_input,proj,ite_true,Bool.false_eq_true,
    ite_false,canonical_data]
  exact RotationAssembly.exact_paths _ v (GridSparseLabels.input_degree raw cubic)

theorem bit_polynomial : ∃ C k : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^k := by
  obtain ⟨C,k,h⟩:=WordMachine.cost machine
  exact ⟨C,k,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.FromEdges
