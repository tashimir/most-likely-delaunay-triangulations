-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.CycleMarginals
import MostLikelyDelaunay.BridgeWeights

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BridgeExpansion

open CellTests BlockLaw Pattern CycleMarginals BridgeWeights

structure Homogeneous {ι β : Type*} (g : LinearCycle ι) (h : Bridges ι β)
    (a b c ax bx cx : ℝ) : Prop where
  corner : ∀ x q, q = h.left x ∨ q = h.right x → g.a q = a ∧ g.b q = b ∧ g.c q = c
  bridge : ∀ x, h.a x = ax ∧ h.b x = bx ∧ h.c x = cx

theorem normalized_block_bound {V β : Type*} {C : V → Type*}
    [Fintype V] [∀ v, Fintype (C v)] [Fintype β] [DecidableEq (Sigma C)] [DecidableEq β]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (g : (v : V) → LinearCycle (C v))
    (h : Bridges (Sigma C) β) (s : Sigma C ⊕ β → Bool)
    {a b c ax bx cx C₀ D G t t' : ℝ} (H : Homogeneous (flatten g) h a b c ax bx cx)
    (P : FixedBridges.Parameters μ (flatten g) h C₀ D G t t')
    (hp : ∀ x q, q = h.left x ∨ q = h.right x → q ≠ (flatten g).predecessor q)
    (m : ℕ) (hm : Fintype.card (Sigma C) ≤ m) (hn : Fintype.card β ≤ m)
    (ht : t' ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1) :
    |(2:ℝ)^Fintype.card (Sigma C ⊕ β) * ((sharedLaw μ).prod (privateLaw μ)).real
      (readout (flatten g) h ⁻¹' {s}) -
      ((∏ v, FieldLaw.normalized μ (g v) (fun q => s (.inl ⟨v,q⟩))) +
        weight μ a b c ax (-cx) bx * (∑ x, signOf (s (.inr x)) * signOf (s (.inl (h.left x)))) -
        weight μ a b c ax bx cx * (∑ x, signOf (s (.inr x)) * signOf (s (.inl (h.right x)))))| ≤
      BridgeRemainder.constant D * (m:ℝ)^2 * Truncation.mean μ t * Truncation.joint μ t t' := by
  have pair (x : β) :
      BlockEstimate.pair μ (flatten g) h s (h.left x) x + BlockEstimate.pair μ (flatten g) h s (h.right x) x =
        weight μ a b c ax (-cx) bx * (signOf (s (.inr x)) * signOf (s (.inl (h.left x)))) -
        weight μ a b c ax bx cx * (signOf (s (.inr x)) * signOf (s (.inl (h.right x)))) := by
    obtain ⟨h₁,h₂,h₃⟩ := H.corner x _ (Or.inl rfl)
    obtain ⟨h₄,h₅,h₆⟩ := H.corner x _ (Or.inr rfl)
    obtain ⟨h₇,h₈,h₉⟩ := H.bridge x
    simp only [BlockEstimate.pair]
    rw [left_correlation μ P.symmetry (flatten g) h x (hp x _ (Or.inl rfl)) (P.distinct_ends x) (P.zero_ends x).1,
      right_correlation μ P.symmetry (flatten g) h x (hp x _ (Or.inr rfl)) (P.distinct_ends x) (P.zero_ends x).2,
      h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
    ring
  have bound := block_probability_bound μ g h s P m hm hn ht hsize
  simp_rw [pair] at bound
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← add_sub_assoc] at bound
  exact bound

end MostLikelyDelaunay.BridgeExpansion
