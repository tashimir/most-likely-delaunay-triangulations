-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullHardnessLabels
import MostLikelyDelaunay.HullTheorem

namespace MostLikelyDelaunay.HullHardnessBoundary
open MeasureTheory HullSpec HullHardnessWords HullHardness HullHardnessLabels
open HullTheoremLaw HullTheoremLabels HullLabelDecoder HullCyclic
open HullAntiConcentration HullJitterCoupling HullFixedLabels ProbabilityTheory
open HullJitterTriples (location)

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

theorem edges_map {α β : Type*} (f : α → β) (xs : List α) :
    edges (xs.map f)=(edges xs).map (Prod.map f f) := by
  unfold edges
  have e : (xs.map f).drop 1++(xs.map f).take 1=(xs.drop 1++xs.take 1).map f := by
    cases xs <;> simp
  rw [e,List.zip_map]

theorem supported_comp {α β : Type*} (p : β → IncirclePolynomial.Point) {f : α → β}
    (hf : Function.Bijective f) (xs : List α) :
    supported (p ∘ f) xs ↔ supported p (xs.map f) := by
  unfold supported
  rw [List.length_map,List.nodup_map_iff hf.1,edges_map]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h a' b' mem
    obtain ⟨⟨a,b⟩,hab,e⟩:=List.mem_map.1 mem
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj e
    obtain ⟨ne,pos⟩:=h a b hab
    refine ⟨fun q=>ne (hf.1 q),fun c' ca cb=>?_⟩
    obtain ⟨c,rfl⟩:=hf.2 c'
    exact pos c (fun q=>ca (congrArg f q)) (fun q=>cb (congrArg f q))
  · intro h a b mem
    obtain ⟨ne,pos⟩:=h (f a) (f b) (List.mem_map.2 ⟨(a,b),mem,rfl⟩)
    exact ⟨fun q=>ne (congrArg f q),fun c ca cb=>pos (f c) (fun q=>ca (hf.1 q)) (fun q=>cb (hf.1 q))⟩

theorem trav_map {α β : Type*} (f : α → β) {xs ys : List α} (h : ys=xs.reverse ∨ ∃ k : ℕ,ys=xs.rotate k) :
    ys.map f=(xs.map f).reverse ∨ ∃ k : ℕ,ys.map f=(xs.map f).rotate k := by
  rcases h with rfl | ⟨k,rfl⟩
  · left
    simp
  · right
    exact ⟨k,List.map_rotate f xs k⟩

section
variable (I : HullInstance)

noncomputable def toB : Loop I.sites.length → Boundary (Anchor I.m ⊕ Unit) (Fin I.m) :=
  Quot.map (List.map (posEquiv I)) (fun _ _ h=>trav_map _ h)

noncomputable def fromB : Boundary (Anchor I.m ⊕ Unit) (Fin I.m) → Loop I.sites.length :=
  Quot.map (List.map (posEquiv I).symm) (fun _ _ h=>trav_map _ h)

theorem toB_loop (xs : List (Fin I.sites.length)) : toB I (loop xs)=boundary (xs.map (posEquiv I)) := rfl

theorem from_to (h : Loop I.sites.length) : fromB I (toB I h)=h := by
  obtain ⟨xs,rfl⟩:=Quot.exists_rep h
  change loop ((xs.map (posEquiv I)).map (posEquiv I).symm)=loop xs
  simp

theorem to_from (h : Boundary (Anchor I.m ⊕ Unit) (Fin I.m)) : toB I (fromB I h)=h := by
  obtain ⟨xs,rfl⟩:=Quot.exists_rep h
  change boundary ((xs.map (posEquiv I).symm).map (posEquiv I))=boundary xs
  simp

theorem realizes_iff (p : Fin I.sites.length → IncirclePolynomial.Point) (h : Loop I.sites.length) :
    realizes (p ∘ (posEquiv I).symm) (toB I h) ↔ Realizes p h := by
  constructor
  · rintro ⟨ys,hy,sup⟩
    refine ⟨ys.map (posEquiv I).symm,?_,(supported_comp p (posEquiv I).symm.bijective ys).1 sup⟩
    have e1 : toB I (loop (ys.map (posEquiv I).symm))=toB I h := by
      rw [toB_loop,List.map_map,Equiv.self_comp_symm,List.map_id]
      exact hy
    have e2:=congrArg (fromB I) e1
    rwa [from_to,from_to] at e2
  · rintro ⟨xs,rfl,sup⟩
    refine ⟨xs.map (posEquiv I),rfl,?_⟩
    rw [←supported_comp _ (posEquiv I).bijective]
    have e : (p ∘ (posEquiv I).symm) ∘ (posEquiv I)=p := by
      funext k
      simp
    rw [e]
    exact sup

theorem boundaryProb_word (h : Loop I.sites.length) :
    HullHardnessWords.boundaryProb I.sites h=HullTheoremCyclic.boundaryProb I (toB I h) := by
  unfold HullTheoremCyclic.boundaryProb
  rw [boundaryLaw_eq]
  have mp:=measurePreserving_piCongrLeft (fun _ : DLab I.m=>standardPair) (posEquiv I)
  have meas : MeasurableSet {z : DLab I.m → IncirclePolynomial.Point |
      realizes (site (physCentre I) (physScale I) z) (toB I h)} :=
    (site_preserving (physCentre I) (physScale I)).measurable (boundary_meas _)
  refine Eq.trans ?_ (mp.measureReal_preimage meas.nullMeasurableSet)
  change (Measure.pi fun _ : Fin I.sites.length=>standardPair).real _=_
  congr 1
  ext z
  have key : site (physCentre I) (physScale I)
      (MeasurableEquiv.piCongrLeft (fun _ : DLab I.m=>IncirclePolynomial.Point) (posEquiv I) z)=
        points I.sites z ∘ (posEquiv I).symm := by
    funext j
    obtain ⟨k,rfl⟩:=(posEquiv I).surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    change location (physCentre I (posEquiv I k)) (physScale I (posEquiv I k))
        ((MeasurableEquiv.piCongrLeft (fun _ : DLab I.m=>IncirclePolynomial.Point) (posEquiv I) z) (posEquiv I k))=
      location (centreOf I.sites k) (scaleOf I.sites k) (z k)
    rw [MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : DLab I.m=>IncirclePolynomial.Point),
      centre_comp,scale_comp]
    rfl
  change Realizes (points I.sites z) h ↔ realizes (site (physCentre I) (physScale I)
    (MeasurableEquiv.piCongrLeft (fun _ : DLab I.m=>IncirclePolynomial.Point) (posEquiv I) z)) (toB I h)
  rw [key,realizes_iff]

theorem mode_transfer {h : Loop I.sites.length} (mode : BoundaryMode I.sites h) :
    ∀ z,HullTheoremCyclic.boundaryProb I z≤HullTheoremCyclic.boundaryProb I (toB I h) := by
  intro z
  have t:=mode (fromB I z)
  rwa [boundaryProb_word,boundaryProb_word,to_from] at t

theorem cand_loop {a : List ℕ} (hm : I.m=a.length) (xs : List (Fin I.sites.length)) (i : Fin I.m) :
    i∈candidates (toB I (loop xs)) ↔ Fin.cast hm i∈loopCandidates a.length (loop xs) := by
  change i∈((xs.map (posEquiv I)).toFinset).toRight ↔ Fin.cast hm i∈readCandidates a.length (xs.map Fin.val)
  simp only [Finset.mem_toRight,List.mem_toFinset,List.mem_map,readCandidates,Finset.mem_filter,
    Finset.mem_univ,true_and,Fin.val_cast]
  constructor
  · rintro ⟨k,hk,e⟩
    have:=(pos_eq_inr I k i).1 e
    exact ⟨k,hk,by omega⟩
  · rintro ⟨k,hk,e⟩
    exact ⟨k,hk,(pos_eq_inr I k i).2 (by omega)⟩

end

theorem boundaryModesDecode : BoundaryModesDecode := by
  intro a T I _ spec h mode
  obtain ⟨xs,rfl⟩:=Quot.exists_rep h
  have d:=HullTheorem.hull_cyclic_modes_decode spec (toB I (loop xs)) (mode_transfer I mode)
  exact transfer spec.items _ _ (fun i=>cand_loop I spec.items xs i) d

theorem hull_cyclic_order_search_np_hard (hard : ClassicalHypotheses.SubsetSumHard) :
    HardnessCore.SearchHard HullBoundarySearch :=
  hull_cyclic_order_search_np_hard_of_modes boundaryModesDecode hard

end MostLikelyDelaunay.HullHardnessBoundary
