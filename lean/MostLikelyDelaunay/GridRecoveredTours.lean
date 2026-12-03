-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredFaceIndex

namespace MostLikelyDelaunay.GridRecoveredTours

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn GridRecoveredFaceIndex BitGridInputFaceReach

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

include hp degree simple in
theorem prev_next (d : Dart es v) :
    prev (output x P) (next (output x P) (encode d))=encode d := by
  obtain ⟨a,b,c,row,inc⟩ := at_dart degree hp x d
  have ds : (d.val.2,d.val.1)∈darts es :=
    (GridRecoveredMap.twin d).property.1
  have m : (d.val.2,d.val.1)∈(↑(atVertex es d.val.2) : Multiset (Port n)) := by
    change (d.val.2,d.val.1)∈atVertex es d.val.2
    simp [atVertex,ds]
  rw [inc] at m
  have names : d.val.1=a ∨ d.val.1=b ∨ d.val.1=c := by simpa using m
  obtain ⟨ab,ac,bc⟩ := different es simple _ a b c inc
  obtain ⟨u,w,t⟩ := cyclic_steps _ _ _ ab ac bc
  obtain ⟨s,y,z⟩ := cyclic_steps _ _ _ bc.symm ac.symm ab.symm
  refine Prod.ext ?_ rfl
  change nextTo (((output x P).lookup d.val.2.val).getD []).reverse
    (nextTo (((output x P).lookup d.val.2.val).getD []) d.val.1.val)=d.val.1.val
  rw [row]
  change nextTo [c.val,b.val,a.val] (nextTo [a.val,b.val,c.val] d.val.1.val)=d.val.1.val
  rcases names with k|k|k <;> simp only [k,u,w,t,s,y,z]

theorem prev_encode (d : Dart es v) :
    prev (output x P) (encode d)=encode ((permutation degree simple hp x).symm d) := by
  let f := permutation degree simple hp x
  have inv := prev_next degree simple hp x (f.symm d)
  rw [next_encode degree simple hp x] at inv
  simpa only [show permutation degree simple hp x=f from rfl,Equiv.apply_symm_apply] using inv

theorem prev_tour (d : Dart es v) (a : Arc) : a∈tour (prev (output x P)) (encode d)
    (arcRows (output x P)).length (encode d) ↔
    ∃ e : Dart es v, mark (forward degree simple hp x) d=mark (forward degree simple hp x) e ∧ encode e=a := by
  rw [PlaneEmbeddingTour.cycle_mem (permutation degree simple hp x).symm encode encode_inj _
    (prev_encode degree simple hp x) _ (enough degree simple hp x)]
  apply exists_congr
  intro e
  apply and_congr_left
  intro _
  rw [←Equiv.Perm.inv_def,Equiv.Perm.sameCycle_inv]
  exact (GridRecoveredMap.same_face degree simple hp x d e).symm

end MostLikelyDelaunay.GridRecoveredTours
