-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeomTemplate
import MostLikelyDelaunay.CapSize

namespace MostLikelyDelaunay.GeomSize
open GridEdgeListProducer GridSparseLabels GeomTemplate GeomTable Probability

def count {raw : List Arc} (A : Template raw) (code : ℕ) := Fintype.card (Σ _ : Block code, Cells A.D)

theorem exact_count {raw : List Arc} (A : Template raw) (b : ℕ) :
    count A b=(table b).length*(VisibilityOutline.centres A.D).length := by
  have ct : Fintype.card (Cells A.D)=(VisibilityOutline.centres A.D).length := by
    rw [show Fintype.card (Cells A.D)=Fintype.card (Sigma (Id A.D))+(encoded raw).length by
      simp [Cells]];exact cell_count A.D
  simp [count,Fintype.card_sigma,ct,Block]

theorem sites_le {raw : List Arc} (A : Template raw) (b : ℕ) :
    (GeomTable.sites raw b).length ≤ 8*count A b+4 := by
  classical
  let f (q : Σ _ : Block b, Cells A.D) := CellRealization.centre (cell A q.1 q.2).pos
  have sub : (S raw b).toFinset ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨q,hq⟩:=covers A b p hp
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hq⟩
  have n : (S raw b).toFinset.card≤count A b := by
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have B:=(spec A b).2.2.2.2.2.2.2
  exact B.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 n) 4)

theorem count_key {raw : List Arc} (A : Template raw) (cap r : ℕ) :
    count A (key cap r)=r*SingleSchedule.count A cap := by
  rw [exact_count,CapSize.exact_count,length_key,Nat.mul_assoc]

theorem replicated_sites_le {raw : List Arc} (A : Template raw) (cap r : ℕ) :
    (sites raw (key cap r)).length≤8*(r*SingleSchedule.count A cap)+4 :=
  count_key A cap r ▸ sites_le A _

end MostLikelyDelaunay.GeomSize
