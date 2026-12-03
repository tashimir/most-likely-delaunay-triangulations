-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.HullTheorem

namespace MostLikelyDelaunay.HullTheoremSites
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullLabelDecoder HullCyclic
open HullAntiConcentration HullFixedLabels HullJitterCoupling
open HullBudgetJitter HullSpec
open HullTheoremLaw HullTheoremLabels HullTheoremCyclic HullTheorem

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

theorem nodup_labelOrder (m : ℕ) : (labelOrder m).Nodup := by
  rw [List.nodup_iff_injective_get]
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun x => List.mem_iff_get.mp (mem_labelOrder x),
      by rw [Fintype.card_fin, length_labelOrder, card_dlab]⟩).1

def labelEquiv (m : ℕ) : Fin (labelOrder m).length ≃ DLab m :=
  List.Nodup.getEquivOfForallMemList (labelOrder m) (nodup_labelOrder m) mem_labelOrder

theorem length_sites (I : HullInstance) : I.sites.length = (labelOrder I.m).length := by
  rw [sites_eq, List.length_map]

theorem sites_length (I : HullInstance) : I.sites.length = 2*I.m+4 :=
  (length_sites I).trans (length_labelOrder I.m)

def posEquiv (I : HullInstance) : Fin I.sites.length ≃ DLab I.m :=
  (finCongr (length_sites I)).trans (labelEquiv I.m)

theorem sites_get (I : HullInstance) (k : Fin I.sites.length) :
    I.sites[k] = siteOf I (posEquiv I k) := by
  have h := List.getElem_of_eq (sites_eq I) k.isLt
  rw [List.getElem_map] at h
  exact h

private theorem get_third {α : Type*} (A B C D : List α) (j k : ℕ)
    (hk : k = A.length + B.length + j) (hj : j < C.length) (h : k < (A ++ B ++ C ++ D).length) :
    (A ++ B ++ C ++ D)[k] = C[j] := by
  subst hk
  have h1 : A.length + B.length + j < (A ++ B ++ C).length := by
    simp only [List.length_append]; omega
  have h2 : (A ++ B).length ≤ A.length + B.length + j := by
    simp only [List.length_append]; omega
  rw [List.getElem_append_left h1, List.getElem_append_right h2]
  simp only [List.length_append, Nat.add_sub_cancel_left]

theorem labelOrder_cand (m : ℕ) (i : Fin m) (h : m+3+i.val < (labelOrder m).length) :
    (labelOrder m)[m+3+i.val] = .inr i := by
  have r := get_third ((List.finRange (m+1)).map (fun j => (.inl (.inl (.inl j)) : DLab m)))
    [(.inl (.inl (.inr true)) : DLab m), .inl (.inl (.inr false))]
    ((List.finRange m).map (fun i => (.inr i : DLab m))) [(.inl (.inr ()) : DLab m)] i.val
    (m+3+i.val)
    (by simp only [List.length_map, List.length_finRange, List.length_cons, List.length_nil])
    (by simp only [List.length_map, List.length_finRange]; exact i.isLt) h
  refine r.trans ?_
  simp

theorem posEquiv_symm_cand (I : HullInstance) (i : Fin I.m) :
    ((posEquiv I).symm (.inr i)).val = I.m+3+i.val := by
  have hk : I.m+3+i.val < I.sites.length := by
    have := i.isLt
    rw [sites_length]
    omega
  have e : posEquiv I ⟨I.m+3+i.val, hk⟩ = .inr i :=
    labelOrder_cand I.m i (hk.trans_eq (length_sites I))
  rw [← e, Equiv.symm_apply_apply]

theorem posCentre (I : HullInstance) :
    (fun k : Fin I.sites.length => castP I.sites[k].1) = physCentre I ∘ posEquiv I := by
  funext k
  rw [sites_get]
  rfl

theorem posScale (I : HullInstance) :
    (fun k : Fin I.sites.length => ((I.sites[k].2:ℚ):ℝ)) = physScale I ∘ posEquiv I := by
  funext k
  rw [sites_get]
  rfl

noncomputable def posLabelProb (ss : List ((ℚ×ℚ)×ℚ)) (L : Finset (Fin ss.length)) : ℝ :=
  (Measure.pi fun _ : Fin ss.length => standardPair).real
    {z | labelsAre (site (fun k => castP ss[k].1) (fun k => ((ss[k].2:ℚ):ℝ)) z) L}

theorem posLabelProb_eq (I : HullInstance) (L : Finset (Fin I.sites.length)) :
    posLabelProb I.sites L = labelProb I (L.map (posEquiv I).toEmbedding) := by
  unfold posLabelProb labelProb
  rw [← labelLaw_equiv, labelLaw_eq, ← posCentre, ← posScale]
  rfl

def posCandidates {n : ℕ} (m : ℕ) (L : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ k ∈ L, k.val = m+3+i.val

theorem toRight_map (I : HullInstance) (L : Finset (Fin I.sites.length)) :
    (L.map (posEquiv I).toEmbedding).toRight = posCandidates I.m L := by
  ext i
  simp only [Finset.mem_toRight, Finset.mem_map_equiv, posCandidates, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨_, h, posEquiv_symm_cand I i⟩
  · rintro ⟨k, hk, e⟩
    have : k = (posEquiv I).symm (.inr i) := Fin.ext (e.trans (posEquiv_symm_cand I i).symm)
    rw [← this]
    exact hk

theorem map_symm_map {α β : Type*} (e : α ≃ β) (z : Finset β) :
    (z.map e.symm.toEmbedding).map e.toEmbedding = z := by
  ext x
  simp [Finset.mem_map_equiv]

theorem hull_label_positions_decode {a : List ℕ} {T : ℕ} {I : HullInstance}
    (spec : HullInstanceSpec a T I) (L : Finset (Fin I.sites.length))
    (mode : ∀ z, posLabelProb I.sites z ≤ posLabelProb I.sites L) :
    checkWeight (fun j : Fin I.m => a.getD j 0) T (posCandidates I.m L) = true ↔
      ∃ S, HullDecoding.weight (fun j : Fin I.m => a.getD j 0) S = T := by
  rw [← toRight_map]
  apply hull_label_modes_decode spec
  intro z
  have hz := mode (z.map (posEquiv I).symm.toEmbedding)
  rw [posLabelProb_eq, posLabelProb_eq, map_symm_map] at hz
  exact hz

def PosTraversal (n : ℕ) (xs ys : List (Fin n)) : Prop := ys = xs.reverse ∨ ∃ k : ℕ, ys = xs.rotate k

abbrev PosLoop (n : ℕ) := Quot (PosTraversal n)

def posLoop {n : ℕ} (xs : List (Fin n)) : PosLoop n := Quot.mk _ xs

def PosRealizes {n : ℕ} (p : Fin n → Point) (h : PosLoop n) : Prop :=
  ∃ xs, posLoop xs = h ∧ supported p xs

noncomputable def posBoundaryProb (ss : List ((ℚ×ℚ)×ℚ)) (h : PosLoop ss.length) : ℝ :=
  (Measure.pi fun _ : Fin ss.length => standardPair).real
    {z | PosRealizes (site (fun k => castP ss[k].1) (fun k => ((ss[k].2:ℚ):ℝ)) z) h}

theorem edges_map {α β : Type*} (f : α → β) (xs : List α) :
    edges (xs.map f) = (edges xs).map (Prod.map f f) := by
  unfold edges
  rw [← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]

theorem supported_map {α β : Type*} (e : α ≃ β) (p : β → Point) (xs : List α) :
    supported (p ∘ e) xs ↔ supported p (xs.map e) := by
  unfold supported
  rw [List.length_map, List.nodup_map_iff e.injective, edges_map]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h a b hab
    obtain ⟨⟨a', b'⟩, hm, he⟩ := List.mem_map.mp hab
    simp only [Prod.map, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ne, rest⟩ := h a' b' hm
    refine ⟨fun h' => ne (e.injective h'), fun c ca cb => ?_⟩
    have := rest (e.symm c) (fun h' => ca (by rw [← h', e.apply_symm_apply]))
      (fun h' => cb (by rw [← h', e.apply_symm_apply]))
    simpa [Function.comp] using this
  · intro h a b hab
    have hab' : (e a, e b) ∈ (edges xs).map (Prod.map e e) := List.mem_map.mpr ⟨(a, b), hab, rfl⟩
    obtain ⟨ne, rest⟩ := h (e a) (e b) hab'
    refine ⟨fun h' => ne (by rw [h']), fun c ca cb => ?_⟩
    exact rest (e c) (fun h' => ca (e.injective h')) (fun h' => cb (e.injective h'))

section
variable {n : ℕ} {A J : Type*}

def toBoundary (e : Fin n ≃ A ⊕ J) : PosLoop n → Boundary A J :=
  Quot.lift (fun xs => boundary (xs.map e)) (by
    rintro xs ys (rfl | ⟨k, rfl⟩)
    · show boundary (xs.map e) = boundary (xs.reverse.map e)
      rw [List.map_reverse]
      exact Quot.sound (Or.inl rfl)
    · show boundary (xs.map e) = boundary ((xs.rotate k).map e)
      rw [List.map_rotate]
      exact Quot.sound (Or.inr ⟨k, rfl⟩))

def fromBoundary (e : Fin n ≃ A ⊕ J) : Boundary A J → PosLoop n :=
  Quot.lift (fun ys => posLoop (ys.map e.symm)) (by
    rintro xs ys (rfl | ⟨k, rfl⟩)
    · show posLoop (xs.map e.symm) = posLoop (xs.reverse.map e.symm)
      rw [List.map_reverse]
      exact Quot.sound (Or.inl rfl)
    · show posLoop (xs.map e.symm) = posLoop ((xs.rotate k).map e.symm)
      rw [List.map_rotate]
      exact Quot.sound (Or.inr ⟨k, rfl⟩))

theorem from_to (e : Fin n ≃ A ⊕ J) (h : PosLoop n) : fromBoundary e (toBoundary e h) = h := by
  obtain ⟨xs, rfl⟩ := Quot.exists_rep h
  show posLoop ((xs.map e).map e.symm) = posLoop xs
  rw [List.map_map, Equiv.symm_comp_self, List.map_id]

theorem to_from (e : Fin n ≃ A ⊕ J) (h : Boundary A J) : toBoundary e (fromBoundary e h) = h := by
  obtain ⟨ys, rfl⟩ := Quot.exists_rep h
  show boundary ((ys.map e.symm).map e) = boundary ys
  rw [List.map_map, Equiv.self_comp_symm, List.map_id]

theorem realizes_iff (e : Fin n ≃ A ⊕ J) (p : A ⊕ J → Point) (h : PosLoop n) :
    PosRealizes (p ∘ e) h ↔ realizes p (toBoundary e h) := by
  constructor
  · rintro ⟨xs, rfl, hs⟩
    exact ⟨xs.map e, rfl, (supported_map e p xs).mp hs⟩
  · rintro ⟨ys, hy, hs⟩
    refine ⟨ys.map e.symm, ?_, ?_⟩
    · have := congrArg (fromBoundary e) hy
      rw [from_to] at this
      exact this
    · rw [supported_map, List.map_map, Equiv.self_comp_symm, List.map_id]
      exact hs

end

theorem site_pos (I : HullInstance) (z : Fin I.sites.length → Point) :
    site (fun k : Fin I.sites.length => castP I.sites[k].1) (fun k => ((I.sites[k].2:ℚ):ℝ)) z =
      site (physCentre I) (physScale I)
        (MeasurableEquiv.piCongrLeft (fun _ : DLab I.m => Point) (posEquiv I) z) ∘ posEquiv I := by
  rw [posCentre, posScale]
  funext k
  show physCentre I (posEquiv I k) + physScale I (posEquiv I k) • z k =
    physCentre I (posEquiv I k) + physScale I (posEquiv I k) •
      (MeasurableEquiv.piCongrLeft (fun _ : DLab I.m => Point) (posEquiv I) z) (posEquiv I k)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]

theorem posBoundaryProb_eq (I : HullInstance) (h : PosLoop I.sites.length) :
    posBoundaryProb I.sites h = boundaryProb I (toBoundary (posEquiv I) h) := by
  have mp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : DLab I.m => Point) (posEquiv I))
      (Measure.pi fun _ : Fin I.sites.length => standardPair)
      (Measure.pi fun _ : DLab I.m => standardPair) :=
    measurePreserving_piCongrLeft (α := fun _ : DLab I.m => Point) (fun _ => standardPair)
      (posEquiv I)
  have meas : MeasurableSet {w : DLab I.m → Point |
      realizes (site (physCentre I) (physScale I) w) (toBoundary (posEquiv I) h)} :=
    HullCyclicEvents.boundary_event
      (p := fun j (w : DLab I.m → Point) => site (physCentre I) (physScale I) w j)
      (fun j => by
        show Measurable (fun w : DLab I.m → Point => physCentre I j + physScale I j • w j)
        fun_prop) _
  unfold boundaryProb
  rw [boundaryLaw_eq, ← mp.measureReal_preimage meas.nullMeasurableSet]
  unfold posBoundaryProb
  congr 1
  ext z
  show PosRealizes (site (fun k : Fin I.sites.length => castP I.sites[k].1)
      (fun k => ((I.sites[k].2:ℚ):ℝ)) z) h ↔
    realizes (site (physCentre I) (physScale I)
      (MeasurableEquiv.piCongrLeft (fun _ : DLab I.m => Point) (posEquiv I) z))
        (toBoundary (posEquiv I) h)
  rw [site_pos, realizes_iff]

def posReadCandidates {n : ℕ} (m : ℕ) : PosLoop n → Finset (Fin m) :=
  Quot.lift (fun xs => Finset.univ.filter fun i : Fin m => m+3+i.val ∈ xs.map Fin.val) (by
    intro xs ys hxy
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
    rcases hxy with rfl | ⟨k, rfl⟩
    · simp [List.mem_reverse]
    · simp [List.mem_rotate])

theorem candidates_pos (I : HullInstance) (h : PosLoop I.sites.length) :
    candidates (toBoundary (posEquiv I) h) = posReadCandidates I.m h := by
  obtain ⟨xs, rfl⟩ := Quot.exists_rep h
  ext i
  show i ∈ (xs.map (posEquiv I)).toFinset.toRight ↔
    i ∈ Finset.univ.filter fun i : Fin I.m => I.m+3+i.val ∈ xs.map Fin.val
  simp only [Finset.mem_toRight, List.mem_toFinset, List.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, e⟩
    have hk' : k = (posEquiv I).symm (.inr i) := (Equiv.eq_symm_apply _).mpr e
    exact ⟨k, hk, by rw [hk']; exact posEquiv_symm_cand I i⟩
  · rintro ⟨k, hk, e⟩
    have hk' : k = (posEquiv I).symm (.inr i) := Fin.ext (e.trans (posEquiv_symm_cand I i).symm)
    exact ⟨k, hk, by rw [hk', Equiv.apply_symm_apply]⟩

theorem hull_cyclic_positions_decode {a : List ℕ} {T : ℕ} {I : HullInstance}
    (spec : HullInstanceSpec a T I) (h : PosLoop I.sites.length)
    (mode : ∀ z, posBoundaryProb I.sites z ≤ posBoundaryProb I.sites h) :
    checkWeight (fun j : Fin I.m => a.getD j 0) T (posReadCandidates I.m h) = true ↔
      ∃ S, HullDecoding.weight (fun j : Fin I.m => a.getD j 0) S = T := by
  rw [← candidates_pos]
  apply hull_cyclic_modes_decode spec
  intro z
  have hz := mode (fromBoundary (posEquiv I) z)
  rw [posBoundaryProb_eq, posBoundaryProb_eq, to_from] at hz
  exact hz

theorem hull_label_positions_decide (a : List ℕ) (T : ℕ)
    (L : Finset (Fin (prepared a T).sites.length))
    (mode : ∀ z, posLabelProb (prepared a T).sites z ≤ posLabelProb (prepared a T).sites L) :
    checkWeight (fun j : Fin a.length => a.getD j 0) T (posCandidates a.length L) = true ↔
      (⟨a, T⟩ : ClassicalSubsetSum.Instance).Yes := by
  refine Iff.trans ?_ (yes_iff a T)
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · exact decoder_trivial _ T (Or.inl h0) _
  · exact hull_label_positions_decode (HullPrepareSpec.prepare_spec a T hpos) L mode

theorem hull_cyclic_positions_decide (a : List ℕ) (T : ℕ)
    (h : PosLoop (prepared a T).sites.length)
    (mode : ∀ z, posBoundaryProb (prepared a T).sites z ≤ posBoundaryProb (prepared a T).sites h) :
    checkWeight (fun j : Fin a.length => a.getD j 0) T (posReadCandidates a.length h) = true ↔
      (⟨a, T⟩ : ClassicalSubsetSum.Instance).Yes := by
  refine Iff.trans ?_ (yes_iff a T)
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · exact decoder_trivial _ T (Or.inl h0) _
  · exact hull_cyclic_positions_decode (HullPrepareSpec.prepare_spec a T hpos) h mode

end MostLikelyDelaunay.HullTheoremSites
