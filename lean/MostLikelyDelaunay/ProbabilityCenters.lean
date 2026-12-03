-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityOrder

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CycleRecords CellRealization BarOutline VisibilityOutline RouteGeometry

theorem central_mem (D : Bars n m) {v : Fin n} (q : Id D v) : (window D q).1.2∈walk D v := by
  rw [←middle (walk D v)]; exact List.mem_map.mpr ⟨_,(rows D v).get_mem q,rfl⟩

theorem central_inj (D : Bars n m) (H : GridCellContactModel.Contacts D) (v : Fin n) :
    Function.Injective (fun q : Id D v => (window D q).1.2) := by
  have nd := H.simpleCycles v
  change (walk D v).Nodup at nd
  rw [←middle (walk D v)] at nd
  intro i j eq
  let L:= (rows D v).map (fun w => w.1.2)
  let idx (k : Id D v) : Fin L.length := ⟨k.val,by dsimp [L]; simp⟩
  have same : L.get (idx i)=L.get (idx j) := by simpa [L,idx,window] using eq
  have e := (List.Nodup.get_inj_iff nd).mp same
  exact Fin.ext (congrArg (fun w : Fin L.length => w.val) e)

theorem successor_before (D : Bars n m) (H : GridCellContactModel.Contacts D) {v : Fin n}
    {q r : Id D v} (hit : (window D q).2=(window D r).1.2) : q=pred r := by
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective (pred_injective (rows D v).length) q
  have a:= (predecessor_windows D p).1
  rw [hp,hit] at a
  exact hp.symm.trans (congrArg pred (central_inj D H v a.symm))

theorem positions_injective (D : Bars n m) (H : GridCellContactModel.Contacts D) {t u : ℚ} :
    Function.Injective (fun a : Cells D => (actualCell D t u a).pos) := by
  let W:=List.ofFn (walk D)
  let B:=List.ofFn fun e => bridge (corridor D e)
  have nd : (W.flatten++B).Nodup := by
    change ((List.ofFn fun v => boundary (outline D v)).flatten++B).Nodup; simpa [B,VisibilityOutline.centres,allCentres,List.flatMap_def,List.map_ofFn,Function.comp_def] using H.distinct
  have dis := (List.nodup_append.mp nd).2.2
  have flat : (List.ofFn (walk D)).Pairwise List.Disjoint := (List.nodup_flatten.mp (List.nodup_append.mp nd).1).2
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨i,q⟩:=a; obtain ⟨j,r⟩:=b
      change (window D q).1.2=(window D r).1.2 at h
      have own : i=j := by
        rcases lt_trichotomy i j with lt|eq|gt
        · exact ((List.pairwise_ofFn.mp flat lt) (central_mem D q) (h.symm ▸ central_mem D r)).elim
        · exact eq
        · exact ((List.pairwise_ofFn.mp flat gt) (central_mem D r) (h ▸ central_mem D q)).elim
      subst j; rw [central_inj D H i h]
    | inr e =>
      have source : (window D a.2).1.2∈W.flatten := List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a.1,rfl⟩,central_mem D a.2⟩
      exact (dis _ source _ (List.mem_ofFn.mpr ⟨e,rfl⟩) h).elim
  | inr e =>
    cases b with
    | inl b =>
      have source : (window D b.2).1.2∈W.flatten := List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨b.1,rfl⟩,central_mem D b.2⟩
      exact (dis _ source _ (List.mem_ofFn.mpr ⟨e,rfl⟩) h.symm).elim
    | inr f => exact congrArg Sum.inr (bridges_injective D h)

end MostLikelyDelaunay.Probability
