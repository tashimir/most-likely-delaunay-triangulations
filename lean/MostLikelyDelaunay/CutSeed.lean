-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CutStar
import MostLikelyDelaunay.CutIncidence

namespace MostLikelyDelaunay.CutSeed
open WordMachine PlaneEmbeddingForest PlaneEmbeddingSplice GridForest
open CompilePair (pairWord)
open ForestWalk (tape)
open ForestFromEdges (vertex)
open Fold (side halves)

def machine := Compose.machine
  (PrecisionWords.mk (side true) CutIncidence.machine) CutStar.machine

theorem exact_seed (v : Fin n) (es : Edges (Fin n)) :
    (execute machine (pairWord (vertex v) (tape vertex es)) []).val=VertexContour.piece (seed es v) := by
  rw [machine,Compose.exact_result,PrecisionWords.mk_ok,
    show (execute (side true) (pairWord (vertex v) (tape vertex es)) []).val=vertex v from halves true ..,
    CutIncidence.exact,CutStar.exact]
  rfl

end MostLikelyDelaunay.CutSeed
