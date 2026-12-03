-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullDecoding
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.Rotate

namespace MostLikelyDelaunay.HullLabelDecoder

open HullDecoding HullScore

variable {A I : Type*}

def changeTraversal (xs ys : List (A ⊕ I)) : Prop :=
  ys = xs.reverse ∨ ∃ k : ℕ, ys = xs.rotate k

abbrev Boundary (A I : Type*) := Quot (@changeTraversal A I)

def boundary (xs : List (A ⊕ I)) : Boundary A I := Quot.mk _ xs

def readBoundary [DecidableEq A] [DecidableEq I] (xs : List (A ⊕ I)) : Finset I :=
  xs.toFinset.toRight

theorem readBoundary_perm [DecidableEq A] [DecidableEq I] {xs ys : List (A ⊕ I)}
    (perm : xs.Perm ys) : readBoundary xs = readBoundary ys := by
  ext i
  simp only [readBoundary, Finset.mem_toRight, List.mem_toFinset]
  exact perm.mem_iff

def candidates [DecidableEq A] [DecidableEq I] : Boundary A I → Finset I :=
  Quot.lift readBoundary (by
    intro xs ys h
    rcases h with rfl | ⟨k, rfl⟩
    · exact readBoundary_perm xs.reverse_perm.symm
    · exact readBoundary_perm (xs.rotate_perm k).symm)

def canonicalBoundary [DecidableEq I] (template : List (A ⊕ I)) (S : Finset I) :
    Boundary A I :=
  boundary (template.filter (fun | .inl _ => true | .inr i => decide (i ∈ S)))

theorem read_canonical [DecidableEq A] [DecidableEq I] (template : List (A ⊕ I))
    (allCandidates : ∀ i : I, Sum.inr i ∈ template) (S : Finset I) :
    candidates (canonicalBoundary template S) = S := by
  ext i
  change i ∈ (List.toFinset (template.filter
    (fun | .inl _ => true | .inr j => decide (j ∈ S)))).toRight ↔ i ∈ S
  simp [allCandidates i]

def checkWeight (a : I → ℕ) (T : ℕ) (S : Finset I) : Bool :=
  decide (weight a S = T)

structure Bounds {H : Type*} [Fintype I] (a : I → ℕ) (T : ℕ)
    (tag : Finset I → H) (prob : H → ℝ) (B ℓ Q : ℝ) : Prop where
  lo : 7 / 8 ≤ B
  hi : B ≤ 1
  step_pos : 0 < ℓ
  small : ℓ ≤ 1
  target : ℓ * T ≤ 1 / 8
  sizes : ∀ S, ℓ * weight a S ≤ 1 / 8
  baseline : 1 / (2 : ℝ) ^ Fintype.card I ≤ Q
  precision : ∀ S, |prob (tag S) - Q * score B (B + ℓ * T)⁻¹ (ℓ * weight a S)| ≤
    (1 / (2 : ℝ) ^ Fintype.card I) * ℓ ^ 2 / 32
  outside : ∀ h, (∀ S, tag S ≠ h) → prob h ≤ (1 / (2 : ℝ) ^ Fintype.card I) / 16

private theorem check_mode {H : Type*} [Fintype I] (a : I → ℕ) (T : ℕ)
    (tag : Finset I → H) (prob : H → ℝ) (B ℓ Q : ℝ)
    (b : Bounds a T tag prob B ℓ Q) (read : H → Finset I)
    (extract : ∀ S, read (tag S) = S) (h : H) (mode : ∀ z, prob z ≤ prob h) :
    checkWeight a T (read h) = true ↔ ∃ S, weight a S = T := by
  simp only [checkWeight, decide_eq_true_eq]
  constructor
  · exact fun hit => ⟨_,hit⟩
  · intro yes
    obtain ⟨S, hs, hit⟩ := every_mode a T tag prob B ℓ Q b.lo b.hi b.step_pos b.small
      b.target b.sizes b.baseline b.precision b.outside yes h mode
    rwa [← hs, extract]

theorem labels_one_call [Fintype I] (a : I → ℕ) (T : ℕ) (polygon : Finset A)
    (prob : Finset (A ⊕ I) → ℝ) (B ℓ Q : ℝ)
    (b : Bounds a T (fun S => polygon.disjSum S) prob B ℓ Q)
    (h : Finset (A ⊕ I)) (mode : ∀ z, prob z ≤ prob h) :
    checkWeight a T h.toRight = true ↔ ∃ S, weight a S = T :=
  check_mode a T _ prob B ℓ Q b Finset.toRight (fun S => by simp) h mode

theorem boundary_one_call [Fintype I] [DecidableEq A] [DecidableEq I] (a : I → ℕ) (T : ℕ)
    (template : List (A ⊕ I)) (allCandidates : ∀ i : I, Sum.inr i ∈ template)
    (prob : Boundary A I → ℝ) (B ℓ Q : ℝ)
    (b : Bounds a T (canonicalBoundary template) prob B ℓ Q)
    (h : Boundary A I) (mode : ∀ z, prob z ≤ prob h) :
    checkWeight a T (candidates h) = true ↔ ∃ S, weight a S = T :=
  check_mode a T _ prob B ℓ Q b candidates (read_canonical template allCandidates) h mode

end MostLikelyDelaunay.HullLabelDecoder
