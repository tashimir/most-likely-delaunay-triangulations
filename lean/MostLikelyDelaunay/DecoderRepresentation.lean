-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.DecoderCost
import MostLikelyDelaunay.Mode

set_option maxHeartbeats 400000

namespace MostLikelyDelaunay.DecoderRepresentation

open DecoderProgram DecoderBits DecoderCost Original
open GridSparseLabels GridEdgeListProducer Probability OrthogonalVisibility

attribute [local irreducible] GridSparseLabels.names Probability.rows Probability.marked DecoderCost.read

variable (raw : List Arc) {m : ℕ} (D : Bars (names raw).length m) (H : GridCellContactModel.Contacts D)

def rowOf (p : Cells D→Quartet) (i : Vertex raw) : Row :=
  ⟨label raw i,p (.inl ⟨i,marked D H i⟩),(List.finRange (rows D i).length).map (fun j=> p (.inl ⟨i,j⟩))⟩

def blockOf (p : Cells D→Quartet) : Block :=
  ⟨(List.finRange (names raw).length).map (rowOf raw D H p),(List.finRange m).map (fun e => p (.inr e))⟩

variable (p : Cells D→Quartet) (fs : List Face)
def result (q : Cells D) := read fs (p q)
def bits (q : Cells D) := (result raw D p fs q).getD false

theorem selected_set : (selected (read fs) (blockOf raw D H p).rows).toFinset =
    named raw (LinearDecoding.selected (marked D H) (bits raw D p fs)) := by
  ext x
  simp only [selected,blockOf,List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
    named,Finset.mem_map,LinearDecoding.selected,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨row,⟨⟨i,rfl⟩,on⟩,rfl⟩; refine ⟨i,?_,rfl⟩
    change (read fs (p (.inl ⟨i,marked D H i⟩))==some true)=true at on
    change (read fs (p (.inl ⟨i,marked D H i⟩))).getD false=true
    simp [beq_iff_eq.mp on]
  · rintro ⟨i,on,rfl⟩
    refine ⟨rowOf raw D H p i,⟨⟨i,rfl⟩,?_⟩,rfl⟩
    change (read fs (p (.inl ⟨i,marked D H i⟩))).getD false=true at on
    change (read fs (p (.inl ⟨i,marked D H i⟩))==some true)=true
    cases e : read fs (p (.inl ⟨i,marked D H i⟩)) with
    | none => simp [e] at on
    | some val => simpa [e] using on

theorem selected_nodup : (selected (read fs) (blockOf raw D H p).rows).Nodup := by
  let rs:=(blockOf raw D H p).rows
  have full : (rs.map Row.name).Nodup := by
    change (((List.finRange (names raw).length).map (rowOf raw D H p)).map Row.name).Nodup
    rw [List.map_map]
    exact (List.nodup_finRange _).map (label raw).injective
  change ((rs.filter (fun r : Row=>read fs r.marked==some true)).map Row.name).Nodup
  exact List.Nodup.sublist ((List.filter_sublist (l:=rs) (p:=fun r : Row=>read fs r.marked==some true)).map Row.name) full

theorem readable :
    (aligned (read fs) (blockOf raw D H p).rows && ((blockOf raw D H p).bridges.all (fun q=>(read fs q).isSome))) = true ↔
    (∀ q,(result raw D p fs q).isSome=true) ∧ LinearDecoding.aligned (marked D H) (bits raw D p fs) := by
  simp only [aligned,blockOf,List.all_map,List.all_eq_true,List.mem_finRange,Bool.and_eq_true,
    rowOf,true_implies,Function.comp_apply]
  constructor
  · rintro ⟨h,b⟩
    have each i (q : Id D i) : result raw D p fs (.inl ⟨i,q⟩)=result raw D p fs (.inl ⟨i,marked D H i⟩) :=
      beq_iff_eq.mp ((h i).2 q)
    refine ⟨?_,fun i q=>congrArg (fun s : Option Bool=>s.getD false) (each i q)⟩
    rintro (⟨i,q⟩|e)
    · rw [each i q];exact (h i).1
    · exact b e
  · rintro ⟨full,equal⟩
    refine ⟨fun i=>⟨full (.inl ⟨i,marked D H i⟩),fun q=>?_⟩,fun e=> full (.inr e)⟩
    apply beq_iff_eq.mpr
    have ok (q : Cells D) : result raw D p fs q=some (bits raw D p fs q) := by
      cases he : result raw D p fs q with
      | none => have h:=full q; simp [he] at h
      | some b => simp [bits,he]
    exact (ok _).trans ((congrArg some (equal i q)).trans (ok _).symm)

theorem independent_iff {X : Finset (Vertex raw)} (simple : (raw++raw.map Prod.swap).Nodup) (xs : List ℕ)
    (hx : xs.toFinset=named raw X) : safe raw xs=true ↔ Score.Independent (GridForest.graph (encoded raw)) X := by
  have inside (a : ℕ) : a∈xs ↔ ∃ i∈X,label raw i=a := by
    rw [←List.mem_toFinset,hx]; exact Finset.mem_map
  rw [safe,List.all_eq_true]
  constructor
  · intro h i hi j hj adj
    rcases (same_edges raw simple i j).mp adj with e|e
    · have ok:=h _ e
      have a:=(inside _).2 ⟨i,hi,rfl⟩
      have b:=(inside _).2 ⟨j,hj,rfl⟩
      simp [a,b] at ok
    · have ok:=h _ e
      have a:=(inside _).2 ⟨i,hi,rfl⟩
      have b:=(inside _).2 ⟨j,hj,rfl⟩
      simp [a,b] at ok
  · intro h e mem
    by_cases both : e.1∈xs ∧ e.2∈xs
    · obtain ⟨i,hi,eq⟩:=(inside _).1 both.1
      obtain ⟨j,hj,eq'⟩:=(inside _).1 both.2
      have adj := (same_edges raw simple i j).2 (.inl (by simpa only [eq,eq',Prod.mk.eta] using mem))
      exact False.elim (h i hi j hj adj)
    · simp only [Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]; exact fun a b=>both ⟨a,b⟩

end MostLikelyDelaunay.DecoderRepresentation
