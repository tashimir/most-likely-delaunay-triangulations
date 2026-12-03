-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingTour
import MostLikelyDelaunay.GridRecoveredMap

namespace MostLikelyDelaunay.GridRecoveredFaceIndex

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn

def next (rs : Rotation) (p : Arc) : Arc :=
  (p.2,nextTo ((rs.lookup p.2).getD []) p.1)
def prev (rs : Rotation) (p : Arc) : Arc :=
  (nextTo ((rs.lookup p.1).getD []).reverse p.2,p.1)
def faceIndex (rs : Rotation) := PlaneEmbeddingTour.key (next rs) (arcRows rs)

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

def encode (d : Dart es v) : Arc := numeric d.val

theorem encode_inj : Function.Injective (encode (es:=es) (v:=v)) := by
  intro a b h
  exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))

include hp degree in
theorem encoded_in (d : Dart es v) : encode d∈arcRows (output x P) :=
  (table_mem degree hp x _).2 ⟨d,rfl⟩

def position (d : Dart es v) : Fin (arcRows (output x P)).length :=
  ⟨_,List.idxOf_lt_length_of_mem (encoded_in degree hp x d)⟩

include simple in
theorem position_bijective : Function.Bijective (position degree hp x) := by
  constructor
  · intro a b eq
    exact encode_inj ((List.idxOf_inj (encoded_in degree hp x a)).1 (congrArg Fin.val eq))
  · intro i
    obtain ⟨d,h⟩ := (table_mem degree hp x _).1 (List.get_mem _ i)
    refine ⟨d,Fin.ext ?_⟩
    change (arcRows (output x P)).idxOf (numeric d.val)=i.val
    rw [h]
    exact (table_nodup degree simple hp x).idxOf_getElem i.val i.isLt

include degree simple hp in
theorem enough : Fintype.card (Dart es v)≤(arcRows (output x P)).length := by
  classical
  have eq := Fintype.card_congr (Equiv.ofBijective _ (position_bijective degree simple hp x))
  simpa using eq.le

theorem next_encode (d : Dart es v) :
    next (output x P) (encode d)=encode (permutation degree simple hp x d) := rfl

theorem code_iff (d e : Dart es v) :
    faceIndex (output x P) (encode d)=faceIndex (output x P) (encode e) ↔
      mark (forward degree simple hp x) d=mark (forward degree simple hp x) e :=
  (PlaneEmbeddingTour.key_eq (permutation degree simple hp x) encode encode_inj _ (next_encode degree simple hp x)
    _ (enough degree simple hp x) (encoded_in degree hp x) d e).trans (GridRecoveredMap.same_face degree simple hp x d e).symm

theorem code_is_min (d : Dart es v) :
    ∃ q : Dart es v, mark (forward degree simple hp x) d=mark (forward degree simple hp x) q ∧
      faceIndex (output x P) (encode d)=(position degree hp x q).val ∧
      ∀ e,mark (forward degree simple hp x) d=mark (forward degree simple hp x) e →
        (position degree hp x q).val≤(position degree hp x e).val := by
  obtain ⟨q,same,key,minimal⟩ := PlaneEmbeddingTour.key_spec (permutation degree simple hp x) encode encode_inj _
    (next_encode degree simple hp x) _ (enough degree simple hp x) d
  exact ⟨q,(GridRecoveredMap.same_face degree simple hp x d q).2 same,key,
    fun e h => minimal _ ((GridRecoveredMap.same_face degree simple hp x d e).1 h)⟩

def faceKeys (rs : Rotation) := ((arcRows rs).map (faceIndex rs)).dedup

noncomputable def faceCode : Classes (forward degree simple hp x) → {k : ℕ // k∈faceKeys (output x P)} :=
  Quotient.lift (fun d => ⟨faceIndex (output x P) (encode d),by
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨_,encoded_in degree hp x d,rfl⟩⟩)
    (fun a b eq => Subtype.ext ((code_iff degree simple hp x a b).2 (Quotient.sound eq)))

theorem codes_bijective : Function.Bijective (faceCode degree simple hp x) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact fun h => (code_iff degree simple hp x _ _).1 (congrArg Subtype.val h)
  · rintro ⟨k,h⟩
    obtain ⟨e,h,eq⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    obtain ⟨d,rfl⟩ := (table_mem degree hp x e).1 h
    exact ⟨mark _ d,Subtype.ext eq⟩

noncomputable def faceEquiv := Equiv.ofBijective _ (codes_bijective degree simple hp x)

end MostLikelyDelaunay.GridRecoveredFaceIndex
