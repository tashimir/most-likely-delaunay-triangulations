-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.Selection

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.LeadingBridge

open BlockLaw Selection
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

theorem pair_correlation (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    (q : ι) (x : β) :
    (∫ v, raw g h {q} {x} v ∂(sharedLaw μ).prod (privateLaw μ)) =
      termMean μ g h {q} ∅ {x} := by
  classical
  rw [moment_eq_sum_terms]
  change (∑ K ∈ ({q} : Finset ι).powerset, termMean μ g h K ({q} \ K) {x}) = _
  rw [Finset.sum_eq_single_of_mem ({q} : Finset ι) (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · simp
  · intro K hK hne
    have hK0 : K = ∅ := ((Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hK)).resolve_right hne)
    subst K
    apply (BridgeTerms.cdf_unmatched_term_cancels μ hsym _ (LocalMeans.measurable_cdf μ)
      (LocalMeans.cdf_mem_unit μ) h.left h.right hone h.a h.b h.c g.predecessor g.a g.b g.c g.field
      ∅ _ {x} (Finset.mem_singleton_self x) (by simp) (by simp)).2

omit [Fintype β] in

theorem single_correction_main_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    (q : ι) (x : β) (H : Finset ι) (hs : Disjoint {q} H) (hne : H.Nonempty) (hθ : g.field q = 0) :
    termMean μ g h {q} H {x} = 0 := by
  classical
  by_contra hn
  obtain ⟨hmain, _, hodd⟩ := nonzero_forces μ hsym g h hone {q} H {x} hs hn
  have sub : H ⊆ {g.predecessor q} := by
    intro k hk
    obtain ⟨i, hi, he⟩ := hmain k hk
    simpa [Finset.mem_singleton.mp hi] using he.symm
  have eq := (Finset.subset_singleton_iff.mp sub).resolve_left hne.ne_empty
  have ho : Odd (({q} : Finset ι).card + H.card + ({x} : Finset β).card) := by
    rw [eq]
    exact ⟨1, rfl⟩
  obtain ⟨i, hi, hf⟩ := hodd ho
  exact hf ((Finset.mem_singleton.mp hi) ▸ hθ)

end MostLikelyDelaunay.LeadingBridge
