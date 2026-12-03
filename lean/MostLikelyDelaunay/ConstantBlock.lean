-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.ConstantDecoding
import MostLikelyDelaunay.BridgeExpansion

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.ConstantBlock

open ConstantDecoding Pattern BlockLaw CellTests CycleMarginals BridgeWeights BridgeExpansion

variable {V E : Type*} {C : V → Type*} [DecidableEq V]

def choice (S : Finset V) (x : E → Bool) : Sigma C ⊕ E → Bool :=
  Sum.elim (fun q => phase S q.1) x

variable [Fintype V] [Fintype E] [∀ v, Fintype (C v)]

noncomputable def probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : (v : V) → LinearCycle (C v))
    (h : Bridges (Sigma C) E) (S : Finset V) (x : E → Bool) :=
  (2:ℝ)^Fintype.card (Sigma C ⊕ E) * ((sharedLaw μ).prod (privateLaw μ)).real
      (readout (flatten g) h ⁻¹' {choice S x})

omit [Fintype V] in
private theorem energy_terms (l r : E → V) (b c M : ℝ) (S : Finset V) (x : E → Bool) :
    energy l r b c M S x =
      b*(∑ e, signOf (x e)*signOf (phase S (l e))) -
      c*(∑ e, signOf (x e)*signOf (phase S (r e))) - 2*M*S.card := by
  unfold energy edgeTerm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem gap [DecidableEq (Sigma C)] [DecidableEq E]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (G : SimpleGraph V) (g : (v : V) → LinearCycle (C v)) (h : Bridges (Sigma C) E)
    (I : Incidence G (fun e => (h.left e).1) (fun e => (h.right e).1))
    {a b c ax bx cx C₀ D G₀ t t' : ℝ} (H : Homogeneous (flatten g) h a b c ax bx cx)
    (P : FixedBridges.Parameters μ (flatten g) h C₀ D G₀ t t')
    (hp : ∀ x q, q = h.left x ∨ q = h.right x → q ≠ (flatten g).predecessor q)
    (m : ℕ) (hm : Fintype.card (Sigma C) ≤ m) (hn : Fintype.card E ≤ m)
    (ht : t' ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1)
    {B K M baseline R : ℝ} (hB : weight μ a b c ax (-cx) bx = B)
    (hK : weight μ a b c ax bx cx = K)
    (hb : 0 < B) (hc : 0 < K) (hlo : 7/5*min B K ≤ M) (hhi : M ≤ 13/5*min B K)
    (hprod : ∀ S : Finset V,
      |(∏ v, FieldLaw.normalized μ (g v) (fun _ => phase S v)) -
        (baseline - 2*M*S.card)| ≤ R)
    {S T : Finset V} (bad : ¬ Score.MaximumIndependent G S) (best : Score.MaximumIndependent G T)
    (x : E → Bool) :
    probability μ g h S x + (4*min B K/5 -
      2*(R+BridgeRemainder.constant D*(m:ℝ)^2*Truncation.mean μ t*Truncation.joint μ t t')) ≤
      probability μ g h T (optimal (fun e => (h.left e).1) (fun e => (h.right e).1) B K T) := by
  refine ConstantDecoding.gap G _ _ I (probability μ g h) (baseline := baseline) hb hc hlo hhi ?_ bad best x
  intro A y
  have bound := normalized_block_bound μ g h (choice A y) H P hp m hm hn ht hsize
  rw [hB,hK] at bound
  change |probability μ g h A y - ((∏ v, FieldLaw.normalized μ (g v) (fun _ => phase A v)) +
    B*(∑ e, signOf (y e)*signOf (phase A (h.left e).1)) -
    K*(∑ e, signOf (y e)*signOf (phase A (h.right e).1)))| ≤ _ at bound
  rw [energy_terms]
  have p' := abs_le.mp (hprod A)
  have q' := abs_le.mp bound
  exact abs_le.mpr ⟨by linarith [p'.1,q'.1],by linarith [p'.2,q'.2]⟩

end MostLikelyDelaunay.ConstantBlock
