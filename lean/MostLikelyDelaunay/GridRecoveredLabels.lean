-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredFaceIndex

namespace MostLikelyDelaunay.GridRecoveredLabels

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn GridTriangularCollar GridRecoveredFaceIndex
  GridRecoveredMap PlaneEmbeddingHandshake PlaneEmbeddingPorts

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

def active (n : ℕ) (rs : Rotation) := nodesOf n rs (arcRows rs) (faceIndex rs)

noncomputable def label : Node (Vertex es v) (Dart es v) (Classes (forward degree simple hp x)) → ℕ
  | .old w => w.val.val
  | .corner d => n+(position degree hp x d).val
  | .hub z => n+(arcRows (output x P)).length+(faceCode degree simple hp x z).val

theorem codes_lt (z : Classes (forward degree simple hp x)) :
    (faceCode degree simple hp x z).val < (arcRows (output x P)).length := by
  induction z using Quotient.inductionOn with
  | _ d =>
    obtain ⟨q,_,h,_⟩ := code_is_min degree simple hp x d
    change faceIndex (output x P) (encode d)<_
    rw [h]
    exact (position degree hp x q).isLt

theorem unique_labels : Function.Injective (label degree simple hp x) := by
  intro a b h
  cases a with
  | old i =>
    cases b with
    | old j => exact congrArg Node.old (Subtype.ext (Fin.ext h))
    | corner j => change i.val.val=n+_ at h; have := i.val.isLt; omega
    | hub j => change i.val.val=n+_+_ at h; have := i.val.isLt; omega
  | corner i =>
    cases b with
    | old j => change n+_=j.val.val at h; have := j.val.isLt; omega
    | corner j =>
      change n+(position degree hp x i).val=n+(position degree hp x j).val at h
      exact congrArg Node.corner ((position_bijective degree simple hp x).1 (Fin.ext (Nat.add_left_cancel h)))
    | hub j =>
      change n+(position degree hp x i).val=n+(arcRows (output x P)).length+_ at h
      have := (position degree hp x i).isLt;omega
  | hub i =>
    cases b with
    | old j => change n+_+_=j.val.val at h; have := j.val.isLt; omega
    | corner j =>
      change n+(arcRows (output x P)).length+_=n+(position degree hp x j).val at h
      have := (position degree hp x j).isLt;omega
    | hub j =>
      change n+(arcRows (output x P)).length+(faceCode degree simple hp x i).val=
        n+(arcRows (output x P)).length+(faceCode degree simple hp x j).val at h
      exact congrArg Node.hub ((codes_bijective degree simple hp x).1 (Subtype.ext (Nat.add_left_cancel h)))

include degree simple hp in
theorem present_iff (k : ℕ) : k∈active n (output x P) ↔ ∃ z,label degree simple hp x z=k := by
  let rs := output x P
  let ds := arcRows rs
  change k∈((rs.map Prod.fst ++ ds.map (fun d => n+ds.idxOf d)) ++
    (faceKeys rs).map (fun i => n+ds.length+i)) ↔ _
  simp only [List.mem_append,List.mem_map]
  constructor
  · rintro ((⟨w,hw,rfl⟩|⟨d,hd,rfl⟩)|⟨i,hi,rfl⟩)
    · obtain ⟨u,_,_,_,eq,_⟩:=members es degree v P hp x w hw
      subst w
      have inside := (presence es v u P hp x).1 (List.mem_map.mpr ⟨_,hw,rfl⟩)
      exact ⟨.old ⟨u,by simpa [localVertices] using inside⟩,rfl⟩
    · obtain ⟨e,rfl⟩ := (table_mem degree hp x d).1 hd
      exact ⟨.corner e,rfl⟩
    · obtain ⟨z,eq⟩:=(codes_bijective degree simple hp x).2 ⟨i,hi⟩
      exact ⟨.hub z,congrArg (fun j => n+ds.length+Subtype.val j) eq⟩
  · rintro ⟨z,rfl⟩
    cases z with
    | old u =>
      have hu : key es u.val=key es v := by simpa only [localVertices,Finset.mem_filter,Finset.mem_univ,true_and] using u.property
      have h := (presence es v u.val P hp x).2 hu
      exact .inl (.inl (List.mem_map.mp h))
    | corner d => exact .inl (.inr ⟨_,encoded_in degree hp x d,rfl⟩)
    | hub z => exact .inr ⟨_,(faceCode degree simple hp x z).property,rfl⟩

noncomputable def equivalence := Equiv.ofBijective
  (fun z => (⟨label degree simple hp x z,(present_iff degree simple hp x _).2 ⟨z,rfl⟩⟩ :
    {k : ℕ // k∈active n (output x P)}))
  ⟨fun a b h => unique_labels degree simple hp x (congrArg Subtype.val h),fun k => by
    obtain ⟨z,eq⟩ := (present_iff degree simple hp x k.val).1 k.property
    exact ⟨z,Subtype.ext eq⟩⟩

theorem collar_active (any : Arc) :
    (collar n (output x P) any).1=active n (output x P) := rfl

end MostLikelyDelaunay.GridRecoveredLabels
