-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Reindex

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Marginal

open BlockLaw Pattern Selection Reindex

private theorem split_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → Finset ι → ℝ) :
    (∑ I : Finset ι, ∑ K ∈ I.powerset, f K (I \ K)) =
      ∑ K : Finset ι, ∑ H ∈ (Finset.univ \ K).powerset, f K H := by
  classical
  let v := fun I : Finset ι => ∑ K ∈ I.powerset, f K (I \ K)
  let e : Finset (ι ⊕ Empty) ≃ Finset ι :=
    Finset.sumEquiv.toEquiv.trans (Equiv.prodUnique _ _)
  have h := BridgeRemainder.reindex_expansion (β := Empty) (fun K H _ => f K H)
  simp only [Finset.powerset_univ, Fintype.sum_unique] at h
  exact (Equiv.sum_comp e v).symm.trans h

variable {ι β : Type*} [Fintype ι] [Fintype β]

noncomputable def cycleProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool) : ℝ :=
  ((sharedLaw μ).prod (privateLaw μ)).real
    ((fun v i => readout g h v (.inl i)) ⁻¹' {fun i => s (.inl i)})

theorem empty_sector_eq_cycle_probability [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool) :
    (∑ K : Finset ι, ∑ H ∈ (Finset.univ \ K).powerset,
      weight s K H ∅ * termMean μ g h K H ∅) =
      (2:ℝ)^Fintype.card ι * cycleProbability μ g h s := by
  classical
  let M := (sharedLaw (ι := ι) μ).prod (privateLaw (ι := ι) (β := β) μ)
  let read := fun v i => readout g h v (.inl i)
  let target := fun i => s (.inl i)
  have hm : Measurable read := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (X := fun _ : ι ⊕ β => Bool) (Sum.inl i)).comp
      (measurable_readout g h)
  have character (I : Finset ι) :
      (∫ v, ∏ i ∈ I, Cycles.signPair (target i) (read v i) ∂M) =
        (∏ i ∈ I, signOf (s (.inl i))) * ∫ v, raw g h I ∅ v ∂M := by
    have hh := character_integral_eq_raw (sharedLaw μ) μ g h s (I.disjSum ∅)
    rw [Finset.toLeft_disjSum, Finset.toRight_disjSum] at hh
    simpa [M, target, read, Finset.prod_disjSum] using hh
  rw [← split_all]
  change _ = (2:ℝ)^Fintype.card ι * M.real (read ⁻¹' {target})
  rw [← Signs.prob_from_signedMoments M read hm target, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro I _
  rw [character I, moment_eq_sum_terms (sharedLaw μ) μ g h I ∅, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  have hu : K ∪ (I \ K) = I := by
    rw [Finset.union_comm, Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hK)]
  simp [weight, hu, termMean]

end MostLikelyDelaunay.Marginal
