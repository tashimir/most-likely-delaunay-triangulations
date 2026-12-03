-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterGuard
import MostLikelyDelaunay.HullLabelDecoder

namespace MostLikelyDelaunay.HullCyclic

open IncirclePolynomial HullLabelDecoder HullJitterGuard

def edges {I : Type*} (xs : List I) : List (I × I) :=
  xs.zip (xs.drop 1 ++ xs.take 1)

def supported {I : Type*} (p : I → Point) (xs : List I) : Prop :=
  3 ≤ xs.length ∧ xs.Nodup ∧
  ∀ a b, (a,b) ∈ edges xs → a ≠ b ∧
    ∀ c, c ≠ a → c ≠ b → 0 < orient (p a) (p b) (p c)

def realizes {A I : Type*} (p : A ⊕ I → Point) (h : Boundary A I) : Prop :=
  ∃ xs, boundary xs = h ∧ supported p xs

theorem supported_iff {I : Type*} {p q : I → Point}
    (signs : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      (0 < orient (p a) (p b) (p c) ↔ 0 < orient (q a) (q b) (q c))) (xs : List I) :
    supported p xs ↔ supported q xs := by
  unfold supported
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h a b he
    obtain ⟨ab, rest⟩ := h a b he
    exact ⟨ab, fun c ca cb => (signs a b c ab ca.symm cb.symm).mp (rest c ca cb)⟩
  · intro h a b he
    obtain ⟨ab, rest⟩ := h a b he
    exact ⟨ab, fun c ca cb => (signs a b c ab ca.symm cb.symm).mpr (rest c ca cb)⟩

theorem preserve {A I : Type*} (p d : A ⊕ I → Point) {R τ δ : ℝ}
    (τ₀ : 0 ≤ τ) (τ₁ : τ ≤ 1) (dp : 0 < δ) (step : 32*τ*R^2 ≤ δ)
    (base : ∀ i, boxed (p i) R) (move : ∀ i, boxed (d i) (τ*R))
    (margin : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → δ < |orient (p a) (p b) (p c)|)
    (h : Boundary A I) : realizes p h ↔ realizes (fun i => p i+d i) h := by
  have signs (a b c : A ⊕ I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      0 < orient (p a) (p b) (p c) ↔
      0 < orient (p a+d a) (p b+d b) (p c+d c) := by
    have det := orientation_error _ _ _ _ _ _ (base a) (base b) (base c) (move a) (move b) (move c)
    have ht : τ^2 ≤ τ := by nlinarith only [mul_nonneg τ₀ (sub_nonneg.mpr τ₁)]
    have small : 16*R*(τ*R)+8*(τ*R)^2 < δ := by
      nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg R), step, dp]
    have bounds := abs_lt.mp (det.trans_lt small)
    rcases lt_abs.mp (margin a b c ab ac bc) with h | h <;> constructor <;> intro pos <;> linarith
  exact exists_congr (fun xs => and_congr_right (fun _ => supported_iff signs xs))

end MostLikelyDelaunay.HullCyclic
