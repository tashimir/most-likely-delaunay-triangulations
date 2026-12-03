-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskRootKeys
import MostLikelyDelaunay.PlaneEmbeddingInput

namespace MostLikelyDelaunay.ChordOwnership
open GridForest GridDiskPacked PlaneEmbeddingInput PlaneEmbeddingForest

theorem entry_iff (es : Edges (Fin n)) (e : Port n) (he : e∈(splitEdges es).chords)
    (i : Fin (roots es).length) :
    e∈chordList es ((roots es).get i) ↔ owner es e.1=i := by
  let v:=(roots es).get i
  have same : key (splitEdges es).tree v=key (splitEdges es).tree e.1 ↔ key es e.1=key es v := by
    exact (((correct (splitEdges es).tree).2.2 v e.1).trans
      ((spanning es v e.1).trans ((correct es).2.2 v e.1).symm)).trans eq_comm
  change e∈(splitEdges es).chords.filter (fun a=>key (splitEdges es).tree v==key (splitEdges es).tree a.1) ↔ _
  simp only [List.mem_filter,he,true_and,beq_iff_eq]
  exact same.trans (by_component es e.1 i)

end MostLikelyDelaunay.ChordOwnership
