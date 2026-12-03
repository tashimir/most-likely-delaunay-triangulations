-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Faces
import MostLikelyDelaunay.Sites

namespace MostLikelyDelaunay.FaceFallback
open LayoutCode BoxLists

def backup : Op ℕ (List FaceGeometry.Triple) :=
  ((Sites.parabolic.comp Faces.classifier).comp optionList).comp (LayoutIndex.hd [])

theorem backup_eq (s : ℕ) :
    backup.val (s+1)=Faces.code (s+1) (Planar.backup s) := by
  let p := fun i : Fin (s+1)=>((i.val:ℚ)+1,((i.val:ℚ)+1)^2)
  change (Faces.classifier.val (Sites.parabolic.val (s+1))).toList.headD []=
    Faces.code (s+1) ((RationalOutput.classify p).getD ∅)
  rw [Sites.parabolic_val,Faces.ok]
  change ((RationalOutput.classify p).map _).toList.headD []=_
  cases v : RationalOutput.classify p with
  | some f=>rfl
  | none=>
    unfold Faces.code FaceCode.code FaceCode.selected
    simp

end MostLikelyDelaunay.FaceFallback
