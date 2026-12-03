-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.DecoderCorrect
import MostLikelyDelaunay.DecoderFaces
import MostLikelyDelaunay.SingleConcreteChart

set_option maxHeartbeats 1200000

namespace MostLikelyDelaunay.DecoderOracle
open CandidateTemplate Enumerated DecoderProgram DecoderBits
open DecoderRepresentation DecoderTape DecoderFaces GridEdgeListProducer

def number (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

attribute [local irreducible] Enumerated.sites Enumerated.table GridSparseLabels.names Probability.rows SingleConcreteChart.vertex

variable {raw : List Arc} (A : Template raw)
def numeric (b : CandidateTemplate.Block cap) (q : Probability.Cells A.D) : Quartet :=
  fun i=>(SingleConcreteChart.vertex A b q i).val
def dictionary (order : List (CandidateTemplate.Block cap)) :=
  order.map (fun b=>blockOf raw A.D A.contacts (numeric A b))

theorem decode (simple : (raw++raw.map Prod.swap).Nodup) (order : List (CandidateTemplate.Block cap))
    (T : Finset (Finset (Fin (sites raw cap).length))) (fs : List Face)
    (enc : faceSet fs=T.map (carry (number _))) :
    let bs:=dictionary A order
    let w:=width fs raw bs
    (run w fs raw bs).val.toFinset=SingleConcreteChart.answer A order T ∧ (run w fs raw bs).cost≤10000*(w+1)^4 := by
  obtain ⟨eq,cost⟩:=DecoderCorrect.exact_answer raw A.D A.contacts simple order (numeric A) fs
  refine ⟨eq.trans ?_,cost⟩
  rw [enc]
  exact DecoderFaces.rename (number _) order A.contacts (SingleConcreteChart.vertex A) T

end MostLikelyDelaunay.DecoderOracle
