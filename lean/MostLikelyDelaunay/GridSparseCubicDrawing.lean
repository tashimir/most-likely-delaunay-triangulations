-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskTotal
import MostLikelyDelaunay.GridSparseInputTransfer

namespace MostLikelyDelaunay.GridSparseLabels
open GridEdgeListProducer PlaneEmbeddingForest PlaneLayoutGrid BitGridInputEmbedding GridDiskPacked

theorem cubic_drawing (raw : List Arc)
    (degree : ∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3)
    (simple : (raw++raw.map Prod.swap).Nodup)
    (planar : ∀ v∈roots (encoded raw),Spherical (encoded raw) v) :
    ∃ (table : List (ℕ×Coord)) (P : GridInput (names raw).length (encoded raw).length),
      fromLabelledEdges raw=some table ∧ (table.map Prod.fst)=names raw ∧ table.length≤2*raw.length ∧
      (∀ i : Fin (names raw).length,table.lookup ((names raw).get i)=some (P.x i,P.y i)) ∧
      (encoded raw).map (decode raw)=raw ∧ P.g=(encoded raw).get ∧ meetsOnlyAtEnds P ∧
      ∀ i,P.x i<2^(30*raw.length+4) ∧ P.y i<2^(30*raw.length+4) := by
  obtain ⟨out,done⟩ := total _ (input_degree raw degree) (input_simple raw simple) planar
  obtain ⟨table,success,keys,small,atLabel,back,edge,plane,bits⟩ := coordinates done
  exact ⟨table,out.grid,success,keys,small,atLabel,back,edge,plane,bits⟩

end MostLikelyDelaunay.GridSparseLabels
