-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredTours
import MostLikelyDelaunay.GridTourOrder
import MostLikelyDelaunay.GridCollarReads

namespace MostLikelyDelaunay.GridRecoveredStars

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn GridRecoveredFaceIndex GridRecoveredLabels
  GridTriangularCollar GridRecoveredMap GridRecoveredTours

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

private noncomputable abbrev M := mapData degree simple hp x
private noncomputable abbrev name := label degree simple hp x

def destinations {D V F : Type} (m : MapData D V F) (g : Node V D F → ℕ) (s : D × Side) (k : ℕ) :=
  List.ofFn (fun i : Fin k => g (start m (GridTriangularCollar.next ((around m)^[i.val] s))))

theorem corner_star (seed : Arc) (d : Dart es v) :
    (collar n (output x P) seed).2.1 (name degree simple hp x (.corner d))=
      destinations (M degree simple hp x) (name degree simple hp x) (d,.ca) 5 := by
  rw [show (collar n (output x P) seed).2.1 (name degree simple hp x (.corner d))=
     GridCollarReads.row n (output x P) seed (GridCollarReads.corner n (output x P) (encode d)) from rfl,
    GridCollarReads.corner_row n _ _ _ (encoded_in degree hp x d),prev_encode degree simple hp x,
    next_encode degree simple hp x]
  let m := M degree simple hp x
  let g := name degree simple hp x
  have same : m.face (m.step.symm d)=m.face d := by
    simpa only [Equiv.apply_symm_apply] using (m.next_face (m.step.symm d)).symm
  change _=[g (.old (m.tail d)),g (.corner (m.step.symm d)),g (.hub (m.face (m.step.symm d))),
    g (.corner (m.step (m.step (m.step.symm d)))),g (.old (m.tail (m.rev (m.step (m.step.symm d)))))]
  rw [same,Equiv.apply_symm_apply]
  rfl

theorem hub_iter {D V F : Type} (m : MapData D V F) (q : D) (k : ℕ) :
    ((around m)^[k]) (q,Side.hc)=(((m.step.symm : D→D)^[k]) q,Side.hc) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,hub_rotation,Function.iterate_succ_apply']

theorem hub_star (seed : Arc) (z : Classes (forward degree simple hp x)) :
    ∃ q : Dart es v,mark _ q=z ∧
      (collar n (output x P) seed).2.1 (name degree simple hp x (.hub z))=
        destinations (M degree simple hp x) (name degree simple hp x) (q,.hc)
          (Function.minimalPeriod ((permutation degree simple hp x).symm : Dart es v→Dart es v) q) := by
  induction z using Quotient.inductionOn with
  | _ d =>
    obtain ⟨q,face,key,_⟩ := code_is_min degree simple hp x d
    refine ⟨q,face.symm,?_⟩
    change GridCollarReads.row n (output x P) seed (GridCollarReads.hub n (output x P) (encode d))=_
    rw [GridCollarReads.hub_row n _ _ _ _ (encoded_in degree hp x q) key,
      GridTourOrder.exact_order (permutation degree simple hp x).symm encode encode_inj _ (prev_encode degree simple hp x) q _
       (enough degree simple hp x),List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    rw [Function.comp_apply]
    change _=name degree simple hp x (start (M degree simple hp x)
      (GridTriangularCollar.next ((around (M degree simple hp x))^[i.val] (q,.hc))))
    rw [hub_iter]
    rfl

end MostLikelyDelaunay.GridRecoveredStars
