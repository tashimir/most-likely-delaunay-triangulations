-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.BridgeRemainder

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Reindex

open BlockLaw Pattern Selection

variable {ι β : Type*} [DecidableEq ι]

def weight (s : ι ⊕ β → Bool) (K H : Finset ι) (X : Finset β) : ℝ :=
  (∏ i ∈ K ∪ H, signOf (s (.inl i))) * ∏ x ∈ X, signOf (s (.inr x))

theorem abs_weight (s : ι ⊕ β → Bool) (K H : Finset ι) (X : Finset β) :
    |weight s K H X| = 1 := by
  have hsign (a : Bool) : |signOf a| = 1 := by cases a <;> norm_num [signOf]
  simp only [weight, abs_mul, Finset.abs_prod, hsign, Finset.prod_const_one, one_mul]

theorem sign_expansion [Fintype ι] [Fintype β] [DecidableEq β]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool) :
    (2 : ℝ)^Fintype.card (ι ⊕ β) * ((sharedLaw μ).prod (privateLaw μ)).real (readout g h ⁻¹' {s}) =
      ∑ X : Finset β, ∑ K : Finset ι, ∑ H ∈ (Finset.univ \ K).powerset,
        weight s K H X * termMean μ g h K H X := by
  classical
  rw [normalized_probability_eq_sum_terms]
  let f := fun K H X => weight s K H X * termMean μ g h K H X
  calc
    _ = ∑ A ∈ (Finset.univ : Finset (ι ⊕ β)).powerset, ∑ K ∈ A.toLeft.powerset,
        f K (A.toLeft \ K) A.toRight := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K hK
      unfold f weight termMean
      have hU : K ∪ (A.toLeft \ K) = A.toLeft := by
        rw [Finset.union_comm, Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hK)]
      rw [hU, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight A (fun j => signOf (s j))]
    _ = _ := by simpa only [Finset.powerset_univ] using BridgeRemainder.reindex_expansion f

end MostLikelyDelaunay.Reindex
