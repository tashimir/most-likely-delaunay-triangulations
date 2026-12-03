-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Rotation
import MostLikelyDelaunay.RotationAssembly

namespace MostLikelyDelaunay.Rotations
open WordMachine BuildCircuit GridForest PlaneEmbeddingForest PlaneEmbeddingInput
open CompilePair (pairWord)
open ForestSplitStep (output)

private def piece := (input.L.pair (input.R.L.pair input.R.R.R.L)).apply BuildTable.component
def machine := ((piece.pair (input.apply RotationAssembly.flips)).apply Rotation.machine).machine

theorem orders (es : Edges (Fin n)) (v : Fin n) (degree : ∀ u,(atVertex es u).length=3) :
    ∃ rs, GridEdgeListProducer.rotation es v=some rs ∧
      (execute machine (RotationAssembly.word es v) []).val=RotationModel.encoding rs := by
  obtain ⟨P,h,found⟩:=BuildTable.retained es v degree
  let x:=(PlaneEmbeddingXor.solve (n+1) (PlaneEmbeddingChords.matrix (rooted P) (terminalPairs P es v))).val
  refine ⟨PlaneEmbeddingProducer.output x P,?_,?_⟩
  · simp [GridEdgeListProducer.rotation,h,PlaneEmbeddingProducer.output,x]
  have p : piece.val (RotationAssembly.word es v)=VertexContour.piece P := by
    simp only [piece,RotationAssembly.word,output,Wire.L,Wire.R,val_apply,val_pair,val_side,val_input,proj,
      Bool.false_eq_true,ite_false,ite_true,found]
  rw [machine,Wire.correct,val_apply,val_pair,p,val_apply,val_input,RotationAssembly.exact_flips es v degree P h]
  exact Rotation.exact_output P x (PlaneEmbeddingSize.no_duplicated_vertices es v P h)

theorem computed (es : Edges (Fin n)) (v : Fin n) (degree : ∀ u,(atVertex es u).length=3)
    (rs : GridEdgeListProducer.Rotation) (hr : GridEdgeListProducer.rotation es v=some rs) :
    (execute machine (RotationAssembly.word es v) []).val=RotationModel.encoding rs := by
  obtain ⟨s,hs,done⟩:=orders es v degree
  rw [hr] at hs
  obtain rfl := Option.some.inj hs
  exact done

end MostLikelyDelaunay.Rotations
