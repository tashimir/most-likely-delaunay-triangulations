-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarConstructionBits
import MostLikelyDelaunay.GridRecoveredNumericRotation
import MostLikelyDelaunay.GridRecoveredOuterSeed

namespace MostLikelyDelaunay.GridCollarOperandBits

open GridEdgeListProducer BitArithmeticWords GridRecoveredFaceIndex GridCollarScanBits GridCollarTableBits
  GridCollarRowBits GridCollarConstructionBits GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable BitGridInputOrbitTransfer
  GridRecoveredLabels GridRecoveredTours BitGridInputFirstReturn GridTriangularCollar

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (hp : (blocks es)[v]=some P) (x : Row (n+1))

theorem label_range (z : Node (GridRecoveredMap.Vertex es v) (Dart es v) (Classes (forward degree simple hp x))) :
    GridRecoveredLabels.label degree simple hp x z < capSize n := by
  have size:=table_size degree hp x
  have cap:=PlaneEmbeddingSize.component_size es v P hp
  unfold capSize
  cases z with
  | old u => exact u.val.isLt.trans_le (by omega)
  | corner d =>
    change n+(position degree hp x d).val<_
    have := (position degree hp x d).isLt
    omega
  | hub z =>
    change n+(arcRows (output x P)).length+(faceCode degree simple hp x z).val<_
    have := codes_lt degree simple hp x z
    omega

include degree simple hp in
theorem table_words (seed : Arc) :
    let rs:=output x P
    let c:=collar n rs seed
    (∀ k∈c.1,k<2^(capSize n)) ∧
    (∀ k∈c.1,∀ a∈c.2.1 k,a<2^(capSize n)) ∧
    (∀ d∈arcRows rs,d.1<2^(capSize n) ∧ d.2<2^(capSize n)) := by
  let rs:=output x P
  have fine : capSize n≤2^(capSize n) := (Nat.lt_two_pow_self).le
  have top (z) := (label_range degree simple hp x z).trans_le fine
  constructor
  · intro k hk
    obtain ⟨z,rfl⟩:=(present_iff degree simple hp x _).1 hk
    exact top z
  constructor
  · intro k hk a ha
    obtain ⟨z,rfl⟩:=(present_iff degree simple hp x _).1 hk
    obtain ⟨p,_,row⟩:=GridRecoveredNumericRotation.full_star degree simple hp x seed z
    rw [row] at ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    exact top _
  · intro d hd
    obtain ⟨a,rfl⟩:=(table_mem degree hp x d).1 hd
    have small : n≤capSize n := by unfold capSize;omega
    exact ⟨a.val.1.isLt.trans_le (small.trans fine),a.val.2.isLt.trans_le (small.trans fine)⟩

include degree simple hp in
theorem working_set (seed : Arc) :
    let c:=collar n (output x P) seed
    c.1.length≤capSize n ∧ ∀ k∈c.1,k≤capSize n ∧ (c.2.1 k).length≤capSize n ∧ ∀ a∈c.2.1 k,a∈c.1 := by
  let rs:=output x P
  let c:=collar n rs seed
  have lim:=physical_bounds degree hp x seed
  refine ⟨lim.2.2,?_⟩
  intro k hk
  obtain ⟨z,rfl⟩:=(present_iff degree simple hp x _).1 hk
  refine ⟨(label_range degree simple hp x z).le,?_,?_⟩
  · have positive:=v.isLt
    cases z with
    | old u =>
      obtain ⟨d,_,adj,_⟩:=GridRecoveredOldStars.old_star degree simple hp x seed u
      rw [adj];simp only [GridRecoveredStars.destinations,List.length_ofFn];unfold capSize;omega
    | corner d =>
      rw [GridRecoveredStars.corner_star degree simple hp x seed d]
      simp only [GridRecoveredStars.destinations,List.length_ofFn];unfold capSize;omega
    | hub h =>
      obtain ⟨q,_,adj⟩:=GridRecoveredStars.hub_star degree simple hp x seed h
      rw [adj];simp only [GridRecoveredStars.destinations,List.length_ofFn]
      exact Function.minimalPeriod_le_card.trans ((enough degree simple hp x).trans lim.2.1)
  · intro a ha
    obtain ⟨p,_,row⟩:=GridRecoveredNumericRotation.full_star degree simple hp x seed z
    rw [row] at ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    exact (present_iff degree simple hp x _).2 ⟨_,rfl⟩

theorem first_table {E : List (Port n)}
    (cubic : ∀ u,(atVertex E u).length=3) {W : Component n} (hW : (blocks E)[v]=some W) (flips : Row (n+1)) :
    ∃ d : Dart E v,(arcRows (output flips W)).head?=some (encode d) ∧
      let rs:=output flips W
      let c:=collar n rs (encode d)
      (material n (capSize n) rs (encode d)).val=(c.1.map (fun k => (k,c.2.1 k)),c.2.2) ∧
      (material n (capSize n) rs (encode d)).cost≤1000000000*(n+1)^4 := by
  obtain ⟨d,first⟩:=GridRecoveredOuterSeed.first cubic hW flips
  have result:=from_rows cubic hW flips (encode d)
  exact ⟨d,first,result.1,result.2.1⟩

theorem vertex_count {N : ℕ} (E : List (Port N)) (cubic : ∀ u,(atVertex E u).length=3) :
    N≤2*E.length := by
  apply used_labels
  intro u
  have pos : 0<(atVertex E u).length := by rw [cubic];decide
  let d := (atVertex E u)[0]'pos
  have inList : d∈atVertex E u := List.getElem_mem ..
  obtain ⟨inside,origin⟩ := List.mem_filter.mp inList
  have orig : d.1=u := beq_iff_eq.mp origin
  rcases (BitGridInputFaceReach.dart_mem E d).1 inside with a|a
  · exact ⟨d,a,.inl orig.symm⟩
  · exact ⟨d.swap,a,.inr orig.symm⟩

include degree hp in
theorem edge_list_cost (seed : Arc) :
    (material n (capSize n) (output x P) seed).cost≤16000000000*(es.length+1)^4 ∧
    ∀ k,(readRow n (capSize n) (output x P) (arcRows (output x P)) seed k).cost≤100000000*(es.length+1)^3 := by
  have nv : n+1≤2*(es.length+1) := by have := vertex_count es degree;omega
  have result:=from_rows degree hp x seed
  have rowBound : rowCap (capSize n) (capSize n)≤10000000*(n+1)^3 := by
    unfold rowCap groupCap stepCap cornerCap faceCap slot capSize
    nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]
  constructor
  · calc _ ≤ _ := result.2.1
         _ ≤ 1000000000*(2*(es.length+1))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nv _)
         _ = _ := by ring
  · intro k
    calc _ ≤ _ := result.2.2 k
         _ ≤ _ := rowBound
         _ ≤ 10000000*(2*(es.length+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nv _)
         _ ≤ _ := by nlinarith only [Nat.zero_le ((es.length+1)^3)]

end MostLikelyDelaunay.GridCollarOperandBits
