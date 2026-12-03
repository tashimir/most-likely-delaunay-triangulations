-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.Mode

namespace MostLikelyDelaunay.DecoderFaces
open ReadDecoder GridSparseLabels GridEdgeListProducer OrthogonalVisibility Probability

def carry {I J : Type*} (e : I ↪ J) : Finset I ↪ Finset J :=
  ⟨Finset.map e,Finset.map_injective e⟩

theorem triangle {I J : Type*} [DecidableEq I] [DecidableEq J] (e : I ↪ J)
    (q : Fin 4→I) (s side : Bool) :
    labelledFace (fun i=>e (q i)) s side=(labelledFace q s side).map e := by
  cases s <;> cases side <;> simp [labelledFace]

theorem table {I J Q : Type*} [DecidableEq I] [DecidableEq J] (e : I ↪ J) (T : Finset (Finset I))
    (v : Q→Fin 4→I) (s : Q→Bool) :
    faceTable (T.map (carry e)) (fun q i=>e (v q i)) s=faceTable T v s := by
  funext q b side
  unfold faceTable
  rw [triangle]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact Finset.mem_map' (carry e)

theorem rename {raw : List Arc} {m : ℕ} {D : Bars (names raw).length m}
    {B I J : Type*} [DecidableEq I] [DecidableEq J] (e : I ↪ J) (order : List B)
    (H : GridCellContactModel.Contacts D) (v : B→Cells D→Fin 4→I) (T : Finset (Finset I)) :
    Mode.answer raw order H (fun b q i=>e (v b q i)) (T.map (carry e))=
      Mode.answer raw order H v T := by
  unfold Mode.answer ReadDecoder.decodeFaces
  simp only [table]

end MostLikelyDelaunay.DecoderFaces
