-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.DecoderRepresentation
import MostLikelyDelaunay.DecoderTape

namespace MostLikelyDelaunay.DecoderCorrect
open DecoderProgram DecoderBits DecoderCost DecoderRepresentation
open GridSparseLabels GridEdgeListProducer Probability OrthogonalVisibility Mode ReadDecoder

variable (raw : List Arc) {m : ℕ} (D : Bars (names raw).length m) (H : GridCellContactModel.Contacts D)

def cand (p : Cells D→Quartet) (fs : List Face) : Option (Finset (Original.Vertex raw)) :=
  candidate (GridForest.graph (encoded raw)) (marked D H) (readBlock (faceTable (faceSet fs) p (fun _ => false)))

theorem block (simple : (raw++raw.map Prod.swap).Nodup) (p : Cells D→Quartet) (fs : List Face) :
    (eligible fs raw (blockOf raw D H p)).map List.toFinset=
      (cand raw D H p fs).map (Original.named raw) := by
  let f := faceTable (faceSet fs) p (fun _ => false)
  let v := bits raw D p fs
  let S:=LinearDecoding.selected (marked D H) v
  let r:=read fs
  let row:=blockOf raw D H p
  let xs:=selected r row.rows
  have flip (s : Bool) : (s==false)= !s := by cases s <;> rfl
  have vals (q : Cells D) : cellSign (f q)=result raw D p fs q := by
    unfold result DecoderCost.read
    apply congrArg cellSign; funext s side; simp only [f,faceTable,flip]
  have fullIff := readable raw D H p fs
  have image : xs.toFinset=Original.named raw S := selected_set ..
  have check := independent_iff raw simple xs image
  by_cases full : ∀ q,(result raw D p fs q).isSome=true
  · have returned : readBlock f=some v := (readBlock_eq f v).2 (by
      intro q; rw [vals]; cases z : result raw D p fs q
      · have h:=full q; simp [z] at h
      · simp [v,bits,z])
    have ok : ((aligned r row.rows && row.bridges.all (fun q=>(r q).isSome)) && safe raw xs)=true ↔
        LinearDecoding.aligned (marked D H) v ∧ Score.Independent (GridForest.graph (encoded raw)) S := by
      rw [Bool.and_eq_true,fullIff,check]; exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨full,h.1⟩,h.2⟩⟩
    change (if _ then some xs else none).map List.toFinset=
      (candidate _ (marked D H) (readBlock f)).map _
    rw [returned]; dsimp only [candidate,Option.bind_some]
    by_cases good : LinearDecoding.aligned (marked D H) v ∧ Score.Independent (GridForest.graph (encoded raw)) S
    · rw [ite_eq_left (ok.mpr good)]; split
      · exact congrArg some image
      · rename_i reject; exact (reject good).elim
    · rw [ite_eq_right (fun h=>good (ok.mp h))]; split
      · rename_i accept; exact (good accept).elim
      · rfl
  · have fail : ¬ ∀ q,(cellSign (f q)).isSome=true := fun h => full (fun q=>vals q ▸ h q)
    have returned : readBlock f=none := by unfold readBlock; split <;> simp_all
    have skip : ¬(((aligned r row.rows && row.bridges.all (fun q=>(r q).isSome)) && safe raw xs)=true) :=
      fun h=> full ((fullIff.mp (Bool.and_eq_true_iff.mp h).1).1)
    change (if _ then some xs else none).map List.toFinset=(candidate _ _ (readBlock f)).map _
    rw [ite_eq_right skip,returned]; rfl

private theorem best {V : Type*} (g : V ↪ ℕ) (xs : List (List ℕ)) (ys : List (Finset V))
    (matchSets : xs.map List.toFinset=ys.map (fun S=>S.map g))
    (clean : ∀ l∈xs,l.Nodup) : (DecoderCost.largest xs).toFinset=(ReadDecoder.largest ys).map g := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [DecoderCost.largest,ReadDecoder.largest]
    | cons y ys => simp at matchSets
  | cons x xs ih =>
    cases ys with
    | nil => simp at matchSets
    | cons y ys =>
      obtain ⟨one,rest⟩:=List.cons.inj matchSets
      have tail:=ih ys rest (fun a h=>clean a (.tail _ h))
      have inside : DecoderCost.largest xs=[] ∨ DecoderCost.largest xs∈xs := by
        clear ih clean matchSets one rest tail; induction xs with
        | nil => exact .inl rfl
        | cons z zs hz =>
          simp only [DecoderCost.largest]; split
          · exact .inr (.head _)
          · exact hz.imp id (fun h=>.tail _ h)
      have nd : (DecoderCost.largest xs).Nodup :=
        inside.elim (fun e=>e ▸ List.nodup_nil) (fun m=>clean _ (.tail _ m))
      have sizes := congrArg Finset.card one
      have sizes' := congrArg Finset.card tail
      rw [List.toFinset_card_of_nodup (clean _ (.head _)),Finset.card_map] at sizes
      rw [List.toFinset_card_of_nodup nd,Finset.card_map] at sizes'
      simp only [DecoderCost.largest,ReadDecoder.largest]; rw [sizes,sizes']; split <;> assumption

theorem exact_answer (simple : (raw++raw.map Prod.swap).Nodup) {B : Type*} (order : List B)
    (v : B→Cells D→Quartet) (fs : List Face) :
    let bs:=order.map (fun b=>blockOf raw D H (v b))
    let w:=DecoderTape.width fs raw bs
    ((run w fs raw bs).val).toFinset=Mode.answer raw order H v (faceSet fs) ∧
       (run w fs raw bs).cost≤10000*(w+1)^4 := by
  intro bs w
  obtain ⟨eq,cost⟩:=DecoderTape.polynomial fs raw bs
  refine ⟨?_,cost⟩
  rw [eq]
  apply best (Original.label raw)
  · change (List.filterMap _ (order.map _)).map _=(order.filterMap (fun b=>cand raw D H (v b) fs)).map _
    rw [List.filterMap_map,List.map_filterMap,List.map_filterMap]
    apply List.filterMap_congr;intro b _
    exact block raw D H simple (v b) fs
  · intro xs mem
    obtain ⟨row,hit,got⟩:=List.mem_filterMap.mp mem
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp hit
    dsimp only [eligible] at got
    split at got
    · exact Option.some.inj got ▸ selected_nodup raw D H (v b) fs
    · contradiction

end MostLikelyDelaunay.DecoderCorrect
