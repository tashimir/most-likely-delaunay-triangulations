-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestFromEdges
import MostLikelyDelaunay.CompileQuotient
import MostLikelyDelaunay.PrecisionWords
import MostLikelyDelaunay.PlaneEmbeddingHandshake

namespace MostLikelyDelaunay.Dimension
open GridForest PlaneEmbeddingForest WordMachine CompileUnary Fold
open ForestFromEdges (vertex)
open ForestWalkCore (edge)
open ForestWalk (tape)
open CompileQuotient (chunks chunks_le)

private def countM := GraphScan.machine sizePass
private def twice := PrecisionWords.cat countM countM
def machine := call twice (EmptyMachine.fixed (tally 3)) CompileQuotient.machine

theorem vertices (es : Edges (Fin n)) (deg : ∀ u,(atVertex es u).length=3) :
    (execute machine (tape vertex es) []).val=tally n := by
  have h:=PlaneEmbeddingHandshake.input_size es deg
  have two : (execute twice (tape vertex es) []).val=tally (3*n) := by
    have size : (execute countM (tape vertex es) []).val=tally es.length :=
      Fold.count (edge vertex) es
    rw [twice,PrecisionWords.cat_ok,size]
    change List.replicate es.length true++List.replicate es.length true=List.replicate (3*n) true
    rw [←List.replicate_add]
    exact congrArg (fun k=>List.replicate k true) (by omega)
  have div : chunks 3 (3*n) (3*n)=n := by
    apply Nat.le_antisymm ((chunks_le _ (by decide) _ _ le_rfl n).2 le_rfl)
    have le:3*n≤3*chunks 3 (3*n) (3*n):=(chunks_le _ (by decide) _ _ le_rfl _).1 le_rfl
    omega
  rw [machine,invoke,two,EmptyMachine.fixed_ok,CompileQuotient.exact _ _ (by decide),div]

end MostLikelyDelaunay.Dimension
