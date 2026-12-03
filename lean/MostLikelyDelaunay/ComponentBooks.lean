-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.FromEdges
import MostLikelyDelaunay.RootRange
import MostLikelyDelaunay.ChordOwnership

namespace MostLikelyDelaunay.ComponentBooks
open WordMachine BuildCircuit GridForest PlaneEmbeddingForest
open ForestFromEdges (vertex vertex_injective)
open ForestWalk (tape)
open CompilePair (pairWord)
open CompileLists (pack)
open FromEdges (dataWord)
open ForestSplitStep (output)
open GridEdgeListProducer (Arc)

def entry (es : Edges (Fin n)) (v : Fin n) :=
  pairWord (vertex v) (RotationAssembly.paths es v)

private def rootOf := (input.R.pair input.L.R.L).apply ForestWalk.machine
private def body := input.R.pair ((input.R.pair input.L).apply RotationAssembly.machine)
private def empty : Wire := input.apply (EmptyMachine.fixed [])
private def row := (rootOf.test input.R (body.pair empty) empty).machine

private theorem one (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3) (v : Fin n) :
    (execute row (pairWord (dataWord es) (vertex v)) []).val=
      pack (entry es) (if key es v=v then [v] else []) := by
  have root : rootOf.val (pairWord (dataWord es) (vertex v))=vertex (key es v) := by
    simp only [rootOf,dataWord,output,Wire.L,Wire.R,val_apply,val_pair,val_side,val_input,proj,
      Bool.false_eq_true,ite_false,ite_true]
    exact ForestWalk.representative_reverse vertex (vertex_injective _) ..
  have val : body.val (pairWord (dataWord es) (vertex v))=entry es v := by
    simp only [body,entry,Wire.L,Wire.R,val_pair,val_apply,val_side,val_input,proj,Bool.false_eq_true,
      ite_false,ite_true]
    rw [show pairWord (vertex v) (dataWord es)=RotationAssembly.word es v from rfl,RotationAssembly.exact_paths es v deg]
  rw [row,Wire.correct,val_test,root,val_side,val_input,proj]
  simp only [Bool.false_eq_true,ite_false,(vertex_injective _).eq_iff,val_pair,val,empty,val_apply,
    EmptyMachine.fixed_ok]
  split <;> rfl

private def indices := (input.L.apply Dimension.machine).apply RootRange.machine
def machine := ((input.pair indices).apply (CutMap.machine row)).machine

theorem from_forest (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3) :
    (execute machine (dataWord es) []).val=pack (entry es) (GridDiskPacked.roots es) := by
  rw [machine,Wire.correct]
  simp only [indices,val_apply,val_pair,Wire.L,val_side,val_input,dataWord,proj,ite_true,
    Dimension.vertices es deg,RootRange.exact_range]
  change (execute (CutMap.machine row) (pairWord (dataWord es) (pack vertex (List.finRange n))) []).val=_
  rw [CutMap.exact_flatMap (fun (_:Unit)=>dataWord es) vertex (entry es)
      (fun _ v=>if key es v=v then [v] else []) row (fun _ v=>one es deg v) () (List.finRange n)]
  unfold GridDiskPacked.roots
  apply congrArg (pack (entry es))
  generalize List.finRange n=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>by_cases h:key es x=x <;> simp [h,ih]

def fromIncidences := Compose.machine
  (PrecisionWords.mk input.machine ForestSplit.machine) machine

theorem from_incidences (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3) :
    (execute fromIncidences (tape vertex es) []).val=pack (entry es) (GridDiskPacked.roots es) := by
  rw [fromIncidences,Compose.exact_result,PrecisionWords.mk_ok,input.correct,val_input,
    ForestSplit.finite_split vertex (vertex_injective n),(PlaneEmbeddingKeys.split_spec es).1]
  exact from_forest es deg

theorem forest_time : ∃ C d : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost machine
  exact ⟨C,d,fun w=>by simpa using h w []⟩

theorem oriented_endpoints (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3)
    (simple : (darts es).Nodup) (e : Port n) (he : e∈(splitEdges es).chords) :
    let v:=(GridDiskPacked.roots es).get (GridDiskPacked.owner es e.1)
    ∃ P,(PlaneEmbeddingInput.blocks es)[v]=some P ∧ entry es v=pairWord (vertex v)
      (ParityMatrix.book (PlaneEmbeddingInput.rooted P) (PlaneEmbeddingInput.terminalPairs P es v)) ∧
      ∃ c∈PlaneEmbeddingInput.terminalPairs P es v,
        PlaneEmbeddingInput.portName P c.1=e ∧ PlaneEmbeddingInput.portName P c.2=e.swap := by
  let v:=(GridDiskPacked.roots es).get (GridDiskPacked.owner es e.1)
  have mem : e∈PlaneEmbeddingInput.chordList es v :=
    (ChordOwnership.entry_iff es e he _).2 rfl
  obtain ⟨P,h,all⟩:=PlaneEmbeddingInput.from_edges es v deg simple
  obtain ⟨c,hc⟩:=all e mem
  refine ⟨P,h,?_,c,List.mem_filterMap.mpr ⟨e,mem,hc⟩,PlaneEmbeddingInput.chord_names P e c hc⟩
  change entry es v=pairWord (vertex v) (ParityMatrix.book _ (PlaneEmbeddingInput.terminalPairs P es v))
  simp only [entry,RotationAssembly.paths,h,Option.map_some,Option.getD_some]

def fromEdges := Compose.machine FromEdges.data machine

theorem from_edges (raw : List Arc) (k : ℕ)
    (cubic : ∀ u∈GridSparseLabels.names raw,((raw++raw.map Prod.swap).filter (fun e=>e.1==u)).length=3) :
    (execute fromEdges (ClassesEncoding.encode raw k) []).val=
      pack (entry (GridSparseLabels.encoded raw)) (GridDiskPacked.roots (GridSparseLabels.encoded raw)) := by
  rw [fromEdges,Compose.exact_result,FromEdges.canonical_data,from_forest _ (GridSparseLabels.input_degree raw cubic)]

theorem uniform : ∃ (M : Machine) (C d : ℕ),
    (∀ raw k,(∀ u∈GridSparseLabels.names raw,((raw++raw.map Prod.swap).filter (fun e=>e.1==u)).length=3) →
      (execute M (ClassesEncoding.encode raw k) []).val=
        pack (entry (GridSparseLabels.encoded raw)) (GridDiskPacked.roots (GridSparseLabels.encoded raw))) ∧
    (∀ w : Word,(execute M w []).val.length+(execute M w []).cost≤C*(w.length+1)^d) := by
  obtain ⟨C,d,h⟩:=WordMachine.cost fromEdges
  exact ⟨fromEdges,C,d,from_edges,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.ComponentBooks
