-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.SortedGaussianPath
import MostLikelyDelaunay.LineProposition

namespace MostLikelyDelaunay.RationalGaussianPath

open LinePath LineProposition SortedGaussianPath

theorem guarantees {n : ℕ} [NeZero n] (hn : 2≤n) (d : Fin n → ℚ) {v : NNReal} (hv : v≠0) :
    let m := fun i => (d i:ℝ)
    (∀ π, probability m v π/2≤probability m v (permutation d)) ∧
    (∀ a, SymmetricAt m a → ∀ π, probability m v π≤probability m v (permutation d)) ∧
    (LineSortingBits.solve (records d)).2≤n*(n.log2+1) := by
  dsimp only
  have hd : Monotone ((fun i => (d i:ℝ)) ∘ permutation d) := by
    intro i j h
    change (d (permutation d i) : ℝ)≤(d (permutation d j) : ℝ)
    exact_mod_cast (show d (permutation d i)≤d (permutation d j) from monotone d h)
  exact ⟨approximation hn _ hv _ hd,fun _ h => symmetric_optimal hn _ hv _ hd h,comparisons d⟩

theorem exact_four (d : Fin 4 → ℚ) {v : NNReal} (hv : v≠0) (π : Equiv.Perm (Fin 4)) :
    probability (fun i => (d i:ℝ)) v π≤probability (fun i => (d i:ℝ)) v (permutation d) := by
  apply four_optimal _ hv
  intro i j h
  change (d (permutation d i) : ℝ)≤(d (permutation d j) : ℝ)
  exact_mod_cast (show d (permutation d i)≤d (permutation d j) from monotone d h)

end MostLikelyDelaunay.RationalGaussianPath
