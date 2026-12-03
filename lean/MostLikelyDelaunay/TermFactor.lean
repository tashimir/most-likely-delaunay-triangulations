-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.Grouping
import MostLikelyDelaunay.TermDomination
import MostLikelyDelaunay.BridgeBudget

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.TermFactor

open BlockLaw Grouping LocalMajorants BridgeBudget
variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

theorem integral_envelope_eq_product (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (hpred : Function.Injective g.predecessor)
    (K : Finset ι) (X : Finset β) (C G t s : ℝ) (hdiff : ∀ x ∈ X, h.left x ≠ h.right x)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    (hfield : ∀ x ∈ X, g.field (h.left x) = 0 ∧ g.field (h.right x) = 0)
    (hhit : ∀ x ∈ X, h.left x ∈ K ∨ h.right x ∈ K) :
    (∫ z, TermDomination.envelope g h C G t s K X z ∂sharedLaw μ) =
      (∏ x : X, if h.left x ∈ K then (if h.right x ∈ K then bothMean μ C t s else leftMean μ C t s)
        else rightMean μ C t s) *
      ∏ i : remaining (fun x : X => h.left x) (fun x : X => h.right x),
        if i.val ∈ K then soloMean μ C G t (g.field i.val) else 1 := by
  classical
  let l := fun x : X => h.left x
  let r := fun x : X => h.right x
  have hh : ∀ i (x y : X), (i = l x ∨ i = r x) → (i = l y ∨ i = r y) → x = y :=
    fun i x y hx hy => Subtype.ext (hone i x.val y.val hx hy)
  unfold TermDomination.envelope
  conv_lhs => enter [2,z]; rw [← Finset.prod_coe_sort X]
  rw [majorant_integral_eq_groups μ g.predecessor hpred l r (fun x => hdiff x x.property)
    hh K C G t s g.field]
  congr 1
  · apply Finset.prod_congr rfl
    intro x _
    obtain ⟨hl, hr⟩ := hfield x x.property
    have hz : ∀ u, cell C G t 0 u = cell C 0 t 0 u := by simp [cell]
    by_cases hx : h.left x ∈ K <;> by_cases hy : h.right x ∈ K
    · simp [factor, l, r, hx, hy, hl, hr, hz, bothMean]
    · simp [factor, l, r, hx, hy, hl, hz, leftMean]
    · simp [factor, l, r, hx, hy, hr, hz, rightMean]
    · exact False.elim ((hhit x x.property).elim hx hy)
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i.val ∈ K <;> simp [factor, hi, soloMean]

theorem abs_termMean_le_product (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun z : ℝ => -z) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (hpred : Function.Injective g.predecessor)
    (hdiff : ∀ x, h.left x ≠ h.right x)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    {G C₀ C t s : ℝ}
    (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hs : 0 ≤ s) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C)
    (K H : Finset ι) (X : Finset β)
    (hbc : ∀ i ∈ K, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hbridge : ∀ x ∈ X, |h.b x| ≤ C₀*s ∧ |h.c x| ≤ C₀*s)
    (hfield : ∀ x ∈ X, g.field (h.left x) = 0 ∧ g.field (h.right x) = 0)
    (hhit : ∀ x ∈ X, h.left x ∈ K ∨ h.right x ∈ K) :
    |Selection.termMean μ g h K H X| ≤
      (∏ x : X, if h.left x ∈ K then (if h.right x ∈ K then bothMean μ C t s else leftMean μ C t s)
        else rightMean μ C t s) *
      ∏ i : remaining (fun x : X => h.left x) (fun x : X => h.right x),
        if i.val ∈ K then soloMean μ C G t (g.field i.val) else 1 := by
  exact (TermDomination.abs_termMean_le_integral μ hsym g h hLip hG ht hs hC hCG K H X hbc hbridge).trans_eq
    (integral_envelope_eq_product μ g h hpred K X C G t s (fun x _ => hdiff x) hone hfield hhit)

end MostLikelyDelaunay.TermFactor
