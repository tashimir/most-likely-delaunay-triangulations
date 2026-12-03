-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BuildTable
import MostLikelyDelaunay.Dimension
import MostLikelyDelaunay.PathBook
import MostLikelyDelaunay.RotationCut
import MostLikelyDelaunay.PlaneEmbeddingRotationBits

namespace MostLikelyDelaunay.RotationAssembly
open GridForest PlaneEmbeddingForest PlaneEmbeddingInput WordMachine BuildCircuit
open ForestFromEdges (vertex)
open ForestWalk (tape)
open CompilePair (pairWord)
open ForestSplitStep (output)
open ParityMatrix (book)

def word (es : Edges (Fin n)) (v : Fin n) :=
  pairWord (vertex v) (pairWord (tape vertex es) (output vertex (splitEdges es)))

private def size := input.R.L.apply Dimension.machine
private def contour := (input.L.pair (input.R.L.pair input.R.R.R.L)).apply BuildTable.component
private def chords := (input.L.pair input.R.R).apply RotationCut.machine
private def prepare := size.pair (contour.pair chords)
def machine := (prepare.apply PathBook.fromPiece).machine

def paths (es : Edges (Fin n)) (v : Fin n) : Word :=
  (((blocks es)[v]).map (fun P=>book (rooted P) (terminalPairs P es v))).getD []

private theorem size_ok (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3) :
    size.val (word es v)=CompileUnary.tally n := by
  simp only [size,word,Wire.L,Wire.R,val_apply,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true,
    Dimension.vertices es deg]

theorem exact_paths (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3) :
    (execute machine (word es v) []).val=paths es v := by
  obtain ⟨P,hp,found⟩:=BuildTable.retained es v deg
  have partP : contour.val (word es v)=VertexContour.piece P := by
    simp only [contour,word,output,Wire.L,Wire.R,val_apply,val_pair,val_side,val_input,proj,
      Bool.false_eq_true,ite_false,ite_true,found]
  have arcs : chords.val (word es v)=tape vertex (chordList es v) := by
    simp only [chords,word,Wire.L,Wire.R,val_apply,val_pair,val_side,val_input,proj,Bool.false_eq_true,
      ite_false,ite_true,RotationCut.exact_chordList]
  rw [machine,Wire.correct,val_apply,prepare,val_pair,size_ok es v deg,val_pair,partP,arcs,
    PathBook.from_piece _ _ (PlaneEmbeddingSize.no_duplicated_vertices es v P hp),
    (PlaneEmbeddingLookupBits.lists es v P hp _).1]
  simp only [paths,hp,Option.map_some,Option.getD_some,terminalPairs]

theorem all_endpoints (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3)
    (simple : (darts es).Nodup) :
    ∃ P,(blocks es)[v]=some P ∧ (terminalPairs P es v).length=(chordList es v).length ∧
      (execute machine (word es v) []).val=book (rooted P) (terminalPairs P es v) := by
  obtain ⟨P,h,c,_⟩:=compute_component es v deg simple
  exact ⟨P,h,c,by simp [exact_paths es v deg,paths,h]⟩

private def succSize := PrecisionWords.cat (EmptyMachine.fixed [true]) size.machine
def flips := Fold.call machine succSize ParityMatrix.solvePaths

theorem exact_flips (es : Edges (Fin n)) (v : Fin n) (deg : ∀ u,(atVertex es u).length=3)
    (P : Component n) (h : (blocks es)[v]=some P) :
    (execute flips (word es v) []).val=
      EliminationRows.wire (n+1)
        (PlaneEmbeddingXor.solve (n+1) (PlaneEmbeddingChords.matrix (rooted P) (terminalPairs P es v))).val := by
  have sz : (execute succSize (word es v) []).val=List.replicate (n+1) true := by
    rw [succSize,PrecisionWords.cat_ok,EmptyMachine.fixed_ok,size.correct,size_ok es v deg]
    rfl
  rw [flips,Fold.invoke,exact_paths es v deg,paths,h]
  change (execute ParityMatrix.solvePaths (book (rooted P) (terminalPairs P es v)) _).val=_
  rw [sz,ParityMatrix.exact_flips]

theorem bit_polynomial : ∃ C k : ℕ,∀ w : Word,
    (execute machine w []).val.length+(execute machine w []).cost≤C*(w.length+1)^k := by
  obtain ⟨C,k,h⟩:=WordMachine.cost machine
  exact ⟨C,k,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.RotationAssembly
