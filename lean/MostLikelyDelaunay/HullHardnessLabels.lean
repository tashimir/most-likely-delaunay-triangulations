-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullHardness
import MostLikelyDelaunay.HullTheoremLabels

namespace MostLikelyDelaunay.HullHardnessLabels
open MeasureTheory HullSpec HullHardnessWords HullHardness
open HullTheoremLaw HullTheoremLabels HullLabelDecoder

theorem length_eq (I : HullInstance) : I.sites.length=(labelOrder I.m).length := by
  rw [sites_eq,List.length_map]

def pos (I : HullInstance) (k : Fin I.sites.length) : DLab I.m :=
  (labelOrder I.m)[k.val]'(by rw [←length_eq];exact k.isLt)

theorem site_pos (I : HullInstance) (k : Fin I.sites.length) : I.sites[k.val]=siteOf I (pos I k) := by
  rw [List.getElem_of_eq (sites_eq I) k.isLt,List.getElem_map]
  rfl

theorem card_dlab (m : ℕ) : Fintype.card (DLab m)=2*m+4 := by
  simp only [DLab,HullCyclicTemplate.Lab,HullFixedLabels.Anchor,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit]
  omega

theorem pos_surjective (I : HullInstance) : Function.Surjective (pos I) := by
  intro j
  obtain ⟨i,hi,e⟩:=List.getElem_of_mem (mem_labelOrder j)
  exact ⟨⟨i,by rw [length_eq];exact hi⟩,e⟩

theorem pos_bijective (I : HullInstance) : Function.Bijective (pos I) :=
  (Fintype.bijective_iff_surjective_and_card _).2
    ⟨pos_surjective I,by rw [Fintype.card_fin,card_dlab,sites_length]⟩

noncomputable def posEquiv (I : HullInstance) : Fin I.sites.length ≃ DLab I.m :=
  Equiv.ofBijective _ (pos_bijective I)

theorem centre_comp (I : HullInstance) : centreOf I.sites=physCentre I ∘ posEquiv I := by
  funext k
  change castP I.sites[k.val].1=castP (siteOf I (pos I k)).1
  rw [site_pos]

theorem scale_comp (I : HullInstance) : scaleOf I.sites=physScale I ∘ posEquiv I := by
  funext k
  change ((I.sites[k.val].2 : ℚ) : ℝ)=((siteOf I (pos I k)).2 : ℝ)
  rw [site_pos]

theorem labelProb_word (I : HullInstance) (L : Finset (Fin I.sites.length)) :
    HullHardnessWords.labelProb I.sites L=
      HullTheoremLabels.labelProb I (L.map (posEquiv I).toEmbedding) := by
  have h : HullHardnessWords.labelProb I.sites L=labelLaw (centreOf I.sites) (scaleOf I.sites) L :=
    (labelLaw_eq _ _ _).symm
  rw [h,centre_comp,scale_comp,labelLaw_equiv]
  rfl

theorem mode_transfer (I : HullInstance) {L : Finset (Fin I.sites.length)} (h : LabelMode I.sites L) :
    ∀ z,HullTheoremLabels.labelProb I z≤
      HullTheoremLabels.labelProb I (L.map (posEquiv I).toEmbedding) := by
  intro z
  have t:=h (z.map (posEquiv I).symm.toEmbedding)
  rw [labelProb_word,labelProb_word] at t
  have hz : (z.map (posEquiv I).symm.toEmbedding).map (posEquiv I).toEmbedding=z := by
    ext x
    simp
  rwa [hz] at t

theorem labelOrder_inr (m : ℕ) (i : Fin m) : (labelOrder m)[m+3+i.val]?=some (.inr i) := by
  simp only [labelOrder,List.getElem?_append,List.length_map,List.length_finRange,List.append_assoc,
    List.cons_append,List.nil_append,List.getElem?_map]
  rw [ite_eq_right (by omega),show m+3+i.val-(m+1)=i.val+2 by omega]
  simp [i.isLt]

theorem pos_eq_inr (I : HullInstance) (k : Fin I.sites.length) (i : Fin I.m) :
    pos I k=.inr i ↔ k.val=I.m+3+i.val := by
  have lt : I.m+3+i.val<I.sites.length := by rw [sites_length];have:=i.isLt;omega
  have at_i : pos I ⟨_,lt⟩=.inr i := by
    have e:=labelOrder_inr I.m i
    rw [List.getElem?_eq_getElem (by rw [←length_eq];exact lt)] at e
    exact Option.some.inj e
  constructor
  · intro h
    have := (pos_bijective I).1 (h.trans at_i.symm)
    rw [this]
  · intro h
    have : k=⟨_,lt⟩ := Fin.ext h
    rw [this]
    exact at_i

theorem transfer {a : List ℕ} {T m : ℕ} (h : m=a.length) (X : Finset (Fin m))
    (Y : Finset (Fin a.length)) (hXY : ∀ i : Fin m,i∈X ↔ Fin.cast h i∈Y)
    (d : checkWeight (fun j : Fin m=>a.getD j 0) T X=true ↔
      ∃ S,HullDecoding.weight (fun j : Fin m=>a.getD j 0) S=T) :
    checkWeight (fun i : Fin a.length=>a[i]) T Y=true ↔
      ∃ S : Finset (Fin a.length),HullDecoding.weight (fun i=>a[i]) S=T := by
  subst h
  have e : X=Y := by
    ext i
    exact hXY i
  have f : (fun j : Fin a.length=>a.getD j 0)=fun i=>a[i] := by
    funext j
    exact ClassicalSubsetSumArith.getD_lt j.isLt
  rw [←e,←f]
  exact d

theorem labelModesDecode : LabelModesDecode := by
  intro a T I v spec L mode
  have ha : 0<a.length := by
    cases a with
    | nil =>
      have h1 : T≤0 := v.2.2
      have h2 : 1≤T := v.2.1
      omega
    | cons x r => exact Nat.succ_pos _
  have hm : 0<I.m := by rw [spec.items];exact ha
  have d:=HullLabelDecoder.labels_one_call (fun j : Fin I.m=>a.getD j 0) T (polygon I.m)
    (HullTheoremLabels.labelProb I) _ _ _ (labels_bounds spec hm v.2.2)
    (L.map (posEquiv I).toEmbedding) (mode_transfer I mode)
  refine transfer spec.items _ _ (fun i=>?_) d
  simp only [Finset.mem_toRight,Finset.mem_map_equiv,setCandidates,Finset.mem_filter,Finset.mem_univ,
    true_and,Fin.val_cast]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    have:=(pos_eq_inr I ((posEquiv I).symm (.inr i)) i).1 (by
      change posEquiv I ((posEquiv I).symm (.inr i))=_
      exact Equiv.apply_symm_apply _ _)
    rw [this]
    have:=spec.items
    omega
  · rintro ⟨k,hk,e⟩
    have:=(pos_eq_inr I k i).2 (by rw [e];have:=spec.items;omega)
    have kk : k=(posEquiv I).symm (.inr i) := by
      rw [Equiv.eq_symm_apply]
      exact this
    rw [←kk]
    exact hk

theorem hull_label_search_np_hard (hard : ClassicalHypotheses.SubsetSumHard) :
    HardnessCore.SearchHard HullLabelSearch :=
  hull_label_search_np_hard_of_modes labelModesDecode hard

end MostLikelyDelaunay.HullHardnessLabels
