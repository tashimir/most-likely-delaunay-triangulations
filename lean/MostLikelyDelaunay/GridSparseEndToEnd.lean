-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridSparseMeasuredDrawing
import MostLikelyDelaunay.GridDiskDenseBitTime

namespace MostLikelyDelaunay.GridSparseEndToEnd
open GridSparsePipeline GridSparseLabels GridEdgeListProducer PlaneEmbeddingForest BitGridInputEmbedding

def construct (raw : List Arc) (t u : ℚ) :=
  run (fun _ es => GridDiskDenseBitTime.run es) raw t u

theorem contact_layout_and_completion :
    ∃ C k : ℕ, ∀ raw : List Arc, ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup → (∀ v∈GridDiskPacked.roots (encoded raw),Spherical (encoded raw) v) →
      ∃ r, (construct raw t u).val=some r ∧ Certified raw r ∧
        (construct raw t u).cost≤C*(inputSize raw t u+1)^k :=
  GridSparsePipeline.combine _ GridDiskDenseBitTime.bound GridDiskDenseBitTime.from_edges

end MostLikelyDelaunay.GridSparseEndToEnd
