-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SeedRows
import MostLikelyDelaunay.MapEnv

namespace MostLikelyDelaunay.Darts
open WordMachine Fold PrecisionWords CompileLists CompilePair
open BuildCircuit (input)
open ForestFromEdges (vertex)
open ForestWalkCore (edge)
open ForestWalk (tape)
open GridForest PlaneEmbeddingForest

def swap := mk (side false) (side true)
theorem swap_ok (e : Port n) : (execute swap (edge vertex e) []).val=edge vertex e.swap := by
  change (execute swap (pairWord (vertex e.1) (vertex e.2)) []).val=_
  rw [swap,mk_ok,halves,halves]
  rfl

private def both := mk input.machine input.machine
private def flips := thenDo both (MapEnv.machine (thenDo (side false) swap))
theorem flips_ok (es : Edges (Fin n)) : (execute flips (tape vertex es) []).val=tape vertex (es.map Prod.swap) := by
  have one (w : Word) (e : Port n) :
      (execute (thenDo (side false) swap) (pairWord w (edge vertex e)) []).val=edge vertex e.swap := by
    rw [thenDo,Compose.exact_result,halves];exact swap_ok e
  rw [flips,thenDo,Compose.exact_result,both,mk_ok,input.correct,BuildCircuit.val_input]
  exact MapEnv.exact_map id (edge vertex) (edge vertex) (fun _ e=>e.swap) _ one _ es

def machine := cat input.machine flips
theorem exact_darts (es : Edges (Fin n)) : (execute machine (tape vertex es) []).val=tape vertex (darts es) := by
  rw [machine,cat_ok,input.correct,BuildCircuit.val_input,flips_ok,darts,tape,pack_append]

end MostLikelyDelaunay.Darts
