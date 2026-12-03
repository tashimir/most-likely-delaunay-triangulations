-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredLabels

namespace MostLikelyDelaunay.GridRecoveredActive

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  GridRecoveredFaceIndex GridRecoveredLabels PlaneEmbeddingPorts PlaneEmbeddingSplice PlaneEmbeddingTree

private theorem mapNodup {α β : Type} {xs : List α} (f : α → β) (nd : xs.Nodup)
    (inj : ∀ a∈xs,∀ b∈xs,f a=f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨outside,nd⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩:=List.mem_map.mp h
      exact outside (inj _ (by simp [hb]) _ (by simp) eq ▸ hb)
    · exact ih nd (fun p hp q hq => inj p (by simp [hp]) q (by simp [hq]))

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

include degree simple hp in
theorem distinct : (active n (output x P)).Nodup := by
  let rs := output x P
  let ds := arcRows rs
  let verts := rs.map Prod.fst
  let corners := ds.map (fun d => n+ds.idxOf d)
  let faces := (faceKeys rs).map (fun i => n+ds.length+i)
  have ov {i : ℕ} (h : i∈verts) : i<n := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,_,_,rfl,_⟩ := members es degree v P hp x q hq
    exact j.isLt
  have oc {i : ℕ} (h : i∈corners) : n ≤ i ∧ i<n+ds.length := by
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
    have := List.idxOf_lt_length_of_mem ha
    omega
  have ofa {i : ℕ} (h : i∈faces) : n+ds.length ≤ i := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    omega
  have nv : verts.Nodup := output_nodup es v P hp x
  have nc : corners.Nodup := mapNodup _ (table_nodup degree simple hp x)
    (fun _ hd _ _ eq => (List.idxOf_inj hd).1 (Nat.add_left_cancel eq))
  have nf : faces.Nodup := mapNodup _ (List.nodup_dedup _)
    (fun _ _ _ _ eq => Nat.add_left_cancel eq)
  change ((verts++corners)++faces).Nodup
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nv,nc,?_⟩,nf,?_⟩
  · intro i hi j hj e
    have := ov hi;have := oc hj;omega
  · intro i hi j hj e
    have := ofa hj
    rcases List.mem_append.mp hi with h|h
    · have := ov h;omega
    · have := oc h;omega

include degree hp in
theorem length_bound : (active n (output x P)).length ≤ 7*(nodes P).card := by
  let rs := output x P
  let ds := arcRows rs
  have A : rs.length=(nodes P).card := by simpa [rs,projected] using congrArg Multiset.card (output_keys x P)
  have B : ds.length=3*(nodes P).card := table_size degree hp x
  have C : (faceKeys rs).length≤ds.length := by
    simpa [faceKeys,ds] using ((ds.map (faceIndex rs)).dedup_sublist).length_le
  change ((rs.map Prod.fst++ds.map (fun d => n+ds.idxOf d))++(faceKeys rs).map (fun i => n+ds.length+i)).length≤_
  simp only [List.length_append,List.length_map]
  omega

end MostLikelyDelaunay.GridRecoveredActive
