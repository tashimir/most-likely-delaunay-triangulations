-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.VertexContour
import MostLikelyDelaunay.BuildCircuit

namespace MostLikelyDelaunay.Seeds
open PlaneEmbeddingForest WordMachine VertexContour
open ForestFromEdges (vertex)
open CompilePair (pairWord)

def row (r : Fin n × Fin n × Component n) : Word :=
  pairWord (vertex r.1) (pairWord (vertex r.2.1) (piece r.2.2))

end MostLikelyDelaunay.Seeds
