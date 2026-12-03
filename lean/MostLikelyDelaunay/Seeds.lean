-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Darts
import MostLikelyDelaunay.CutSeed

namespace MostLikelyDelaunay.Seeds
open WordMachine VertexContour PrecisionWords Fold CompilePair CompileLists
open PlaneEmbeddingForest GridForest BuildCircuit
open ForestWalkCore (edge)
open ForestWalk (tape)
open ForestFromEdges (vertex)

private def localRow : Wire :=
  let v:=input.R.L
  v.pair (v.pair ((v.pair input.L).apply CutSeed.machine))

private def initial (es : Edges (Fin n)) (e : Port n) := (e.1,e.1,seed es e.1)
private theorem local_ok (es : Edges (Fin n)) (e : Port n) :
    (execute localRow.machine (pairWord (tape vertex es) (edge vertex e)) []).val=row (initial es e) := by
  change (execute localRow.machine (pairWord (tape vertex es) (pairWord (vertex e.1) (vertex e.2))) []).val=_
  rw [localRow.correct]
  simp only [localRow,val_pair,val_apply,val_side,val_input,proj,Bool.false_eq_true,ite_false,ite_true,
    CutSeed.exact_seed,row,initial]

def machine := thenDo (mk input.machine Darts.machine) (MapEnv.machine localRow.machine)
theorem exact_seed_rows (es : Edges (Fin n)) :
    (execute machine (tape vertex es) []).val=pack row ((darts es).map (fun e=>(e.1,e.1,seed es e.1))) := by
  rw [machine,thenDo,Compose.exact_result,mk_ok,input.correct,val_input,Darts.exact_darts]
  exact MapEnv.exact_map (tape vertex) (edge vertex) row initial _ local_ok es (darts es)

end MostLikelyDelaunay.Seeds
