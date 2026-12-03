-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Pattern
import MostLikelyDelaunay.Predecessor
import MostLikelyDelaunay.Parity

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Selection

open BlockLaw

theorem count_main_sets {ι : Type*} [DecidableEq ι] (pred : ι → ι) (K : Finset ι)
    (families : Finset (Finset ι))
    (h : ∀ H ∈ families, ∀ i ∈ H, ∃ k ∈ K, pred k = i) :
    families.card ≤ 2 ^ K.card := by
  have hsub : families ⊆ (K.image pred).powerset := by
    intro H hH
    apply Finset.mem_powerset.mpr
    intro i hi
    exact Finset.mem_image.mpr (h H hH i hi)
  calc
    families.card ≤ (K.image pred).powerset.card := Finset.card_le_card hsub
    _ = 2 ^ (K.image pred).card := Finset.card_powerset _
    _ ≤ 2 ^ K.card := Nat.pow_le_pow_right (by decide) Finset.card_image_le

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def termMean (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (K H : Finset ι) (X : Finset β) : ℝ :=
  ∫ z, BridgeTerms.term μ h.left h.right h.a h.b h.c
    (BridgeTerms.correction (LocalMeans.cdf μ) g.predecessor g.a g.b g.c g.field)
    (BridgeTerms.mainPart (LocalMeans.cdf μ) g.a) K H X z ∂sharedLaw μ

theorem nonzero_forces [DecidableEq β] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    (K H : Finset ι) (X : Finset β) (hdis : Disjoint K H) (hn : termMean μ g h K H X ≠ 0) :
    (∀ q ∈ H, ∃ i ∈ K, g.predecessor i = q) ∧
    (∀ x ∈ X, h.left x ∈ K ∨ h.right x ∈ K) ∧
    (Odd (K.card + H.card + X.card) → ∃ i ∈ K, g.field i ≠ 0) := by
  classical
  constructor
  · intro q hq
    by_contra hnone
    push Not at hnone
    apply hn
    exact (Predecessor.cdf_unmatched_main_cancels μ hsym h.left h.right h.a h.b h.c
      g.predecessor g.a g.b g.c g.field K H X hq hdis hnone).2
  constructor
  · intro x hx
    by_contra hnone
    push Not at hnone
    apply hn
    exact (BridgeTerms.cdf_unmatched_term_cancels μ hsym _ (LocalMeans.measurable_cdf μ)
      (LocalMeans.cdf_mem_unit μ) h.left h.right hone h.a h.b h.c g.predecessor g.a g.b g.c
      g.field K H X hx hnone.1 hnone.2).2
  · intro ho
    by_contra hnone
    push Not at hnone
    exact hn (Parity.odd_term_integral_zero μ hsym h.left h.right h.a h.b h.c
      g.predecessor g.a g.b g.c g.field K H X hnone ho)

theorem count_nonzero_main_sets (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (K : Finset ι) (X : Finset β) (families : Finset (Finset ι))
    (hdis : ∀ H ∈ families, Disjoint K H)
    (hn : ∀ H ∈ families, termMean μ g h K H X ≠ 0) : families.card ≤ 2 ^ K.card := by
  classical
  apply count_main_sets g.predecessor K families
  intro H hH q hq
  by_contra hnone
  push Not at hnone
  apply hn H hH
  exact (Predecessor.cdf_unmatched_main_cancels μ hsym h.left h.right h.a h.b h.c
    g.predecessor g.a g.b g.c g.field K H X hq (hdis H hH) hnone).2

end MostLikelyDelaunay.Selection
