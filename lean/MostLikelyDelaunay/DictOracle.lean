-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.DecoderOracle
import MostLikelyDelaunay.DecoderCorrect
import MostLikelyDelaunay.DecoderFaces
import MostLikelyDelaunay.RepeatedConcreteChart

set_option maxHeartbeats 1200000

namespace MostLikelyDelaunay.DictOracle
open GeomTemplate GeomTable DecoderProgram DecoderBits
open DecoderRepresentation DecoderTape DecoderFaces GridEdgeListProducer

abbrev number := DecoderOracle.number

attribute [local irreducible] GeomTable.sites GeomTable.table GridSparseLabels.names Probability.rows RepeatedConcreteChart.vertex

variable {raw : List Arc} (A : Template raw)
def numeric (b : GeomTemplate.Block cap) (q : Probability.Cells A.D) : Quartet :=
  fun i=>(RepeatedConcreteChart.vertex A b q i).val
def dictionary (order : List (GeomTemplate.Block cap)) :=
  order.map (fun b=>blockOf raw A.D A.contacts (numeric A b))

theorem decode (simple : (raw++raw.map Prod.swap).Nodup) (order : List (GeomTemplate.Block cap))
    (T : Finset (Finset (Fin (sites raw cap).length))) (fs : List Face)
    (enc : faceSet fs=T.map (carry (number _))) :
    let bs:=dictionary A order
    let w:=width fs raw bs
    (run w fs raw bs).val.toFinset=RepeatedConcreteChart.answer A order T ∧ (run w fs raw bs).cost≤10000*(w+1)^4 := by
  obtain ⟨eq,cost⟩:=DecoderCorrect.exact_answer raw A.D A.contacts simple order (numeric A) fs
  refine ⟨eq.trans ?_,cost⟩
  rw [enc]
  exact DecoderFaces.rename (number _) order A.contacts (RepeatedConcreteChart.vertex A) T

end MostLikelyDelaunay.DictOracle
