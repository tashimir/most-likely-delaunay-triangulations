-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTheoremCyclic
import MostLikelyDelaunay.HullPrepareSpec
import MostLikelyDelaunay.ClassicalSubsetSum

namespace MostLikelyDelaunay.HullTheorem
open MeasureTheory HullLabelDecoder HullFixedLabels HullBudgetSpec HullSpec
open HullTheoremLaw HullTheoremLabels HullTheoremCyclic
open HullPrepareTargets

theorem decoder_trivial {m : ℕ} (a : Fin m → ℕ) (T : ℕ)
    (hcase : m = 0 ∨ HullDecoding.weight a Finset.univ < T) (R : Finset (Fin m)) :
    checkWeight a T R = true ↔ ∃ S, HullDecoding.weight a S = T := by
  simp only [checkWeight, decide_eq_true_eq]
  rcases hcase with rfl | lt
  · constructor
    · exact fun h => ⟨R, h⟩
    · rintro ⟨S, hS⟩
      rwa [Finset.eq_empty_of_isEmpty R, ← Finset.eq_empty_of_isEmpty S]
  · have wle (S : Finset (Fin m)) :
        HullDecoding.weight a S ≤ HullDecoding.weight a Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    constructor
    · intro h
      have := wle R
      omega
    · rintro ⟨S, hS⟩
      have := wle S
      omega

section
variable {a : List ℕ} {T : ℕ} {I : HullInstance}

theorem degenerate (spec : HullInstanceSpec a T I) (bad : ¬(0 < I.m ∧ T ≤ a.sum))
    (R : Finset (Fin I.m)) :
    checkWeight (fun j : Fin I.m => a.getD j 0) T R = true ↔
      ∃ S, HullDecoding.weight (fun j : Fin I.m => a.getD j 0) S = T := by
  apply decoder_trivial
  rcases Nat.eq_zero_or_pos I.m with h0 | hpos
  · exact Or.inl h0
  · right
    rw [weight_getD a spec.items]
    have : ¬T ≤ a.sum := fun hT => bad ⟨hpos, hT⟩
    omega

theorem hull_label_modes_decode (spec : HullInstanceSpec a T I) (H : Finset (DLab I.m))
    (mode : ∀ z, labelProb I z ≤ labelProb I H) :
    checkWeight (fun j : Fin I.m => a.getD j 0) T H.toRight = true ↔
      ∃ S, HullDecoding.weight (fun j : Fin I.m => a.getD j 0) S = T := by
  by_cases good : 0 < I.m ∧ T ≤ a.sum
  · exact labels_one_call _ T (polygon I.m) (labelProb I) _ _ _
      (labels_bounds spec good.1 good.2) H mode
  · exact degenerate spec good H.toRight

theorem hull_cyclic_modes_decode (spec : HullInstanceSpec a T I)
    (h : Boundary (Anchor I.m ⊕ Unit) (Fin I.m)) (mode : ∀ z, boundaryProb I z ≤ boundaryProb I h) :
    checkWeight (fun j : Fin I.m => a.getD j 0) T (candidates h) = true ↔
      ∃ S, HullDecoding.weight (fun j : Fin I.m => a.getD j 0) S = T := by
  by_cases good : 0 < I.m ∧ T ≤ a.sum
  · exact boundary_one_call _ T (HullCyclicTemplate.template I.m)
      HullCyclicTemplate.template_candidates (boundaryProb I) _ _ _
      (cyclic_bounds spec good.1 good.2) h mode
  · exact degenerate spec good (candidates h)

end

theorem labels_mode_exists (I : HullInstance) : ∃ H, ∀ z, labelProb I z ≤ labelProb I H :=
  exists_label_mode (physCentre I) (physScale I)

theorem cyclic_mode_exists (I : HullInstance) :
    ∃ h, ∀ z, boundaryProb I z ≤ boundaryProb I h :=
  exists_boundary_mode (physCentre I) (physScale I)

abbrev prepared (a : List ℕ) (T : ℕ) : HullInstance := HullPreparation probeOf shiftsOf a T

theorem hull_label_modes_decode_prepared (a : List ℕ) (T : ℕ) (H : Finset (DLab (prepared a T).m))
    (mode : ∀ z, labelProb (prepared a T) z ≤ labelProb (prepared a T) H) :
    checkWeight (fun j : Fin a.length => a.getD j 0) T H.toRight = true ↔
      ∃ S : Finset (Fin a.length), HullDecoding.weight (fun j : Fin a.length => a.getD j 0) S = T := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · exact decoder_trivial _ T (Or.inl h0) _
  · exact hull_label_modes_decode (HullPrepareSpec.prepare_spec a T hpos) H mode

theorem hull_cyclic_modes_decode_prepared (a : List ℕ) (T : ℕ)
    (h : Boundary (Anchor (prepared a T).m ⊕ Unit) (Fin (prepared a T).m))
    (mode : ∀ z, boundaryProb (prepared a T) z ≤ boundaryProb (prepared a T) h) :
    checkWeight (fun j : Fin a.length => a.getD j 0) T (candidates h) = true ↔
      ∃ S : Finset (Fin a.length), HullDecoding.weight (fun j : Fin a.length => a.getD j 0) S = T := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · exact decoder_trivial _ T (Or.inl h0) _
  · exact hull_cyclic_modes_decode (HullPrepareSpec.prepare_spec a T hpos) h mode

theorem yes_iff (a : List ℕ) (T : ℕ) :
    (∃ S : Finset (Fin a.length), HullDecoding.weight (fun j : Fin a.length => a.getD j 0) S = T) ↔
      (⟨a, T⟩ : ClassicalSubsetSum.Instance).Yes := by
  have e : (fun j : Fin a.length => a.getD j 0) = fun i : Fin a.length => a[i] := by
    funext j
    simp
  show _ ↔ ∃ S : Finset (Fin a.length), HullDecoding.weight (fun i : Fin a.length => a[i]) S = T
  rw [e]

theorem hull_label_modes_decide (a : List ℕ) (T : ℕ) (H : Finset (DLab (prepared a T).m))
    (mode : ∀ z, labelProb (prepared a T) z ≤ labelProb (prepared a T) H) :
    checkWeight (fun j : Fin a.length => a.getD j 0) T H.toRight = true ↔
      (⟨a, T⟩ : ClassicalSubsetSum.Instance).Yes :=
  (hull_label_modes_decode_prepared a T H mode).trans (yes_iff a T)

theorem hull_cyclic_modes_decide (a : List ℕ) (T : ℕ)
    (h : Boundary (Anchor (prepared a T).m ⊕ Unit) (Fin (prepared a T).m))
    (mode : ∀ z, boundaryProb (prepared a T) z ≤ boundaryProb (prepared a T) h) :
    checkWeight (fun j : Fin a.length => a.getD j 0) T (candidates h) = true ↔
      (⟨a, T⟩ : ClassicalSubsetSum.Instance).Yes :=
  (hull_cyclic_modes_decode_prepared a T h mode).trans (yes_iff a T)

end MostLikelyDelaunay.HullTheorem
