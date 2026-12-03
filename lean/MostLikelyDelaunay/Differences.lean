-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.DifferencesProduct
import MostLikelyDelaunay.Hoeffding

namespace MostLikelyDelaunay.Differences
open SamplingMoments DifferencesProduct
open scoped BigOperators

theorem upper_tail {T : Type*} [Fintype T] (p : T→ℝ) (hp : ∀ a,0≤p a) (total : ∑ a,p a=1)
    {n : ℕ} (hn : 0<n) (F : List T→ℝ) {c u : ℝ} (hc : 0<c) (hu : 0<u)
    (bounded : ∀ (l r : List T) (a b : T),l.length+r.length+1=n → |F (l++a::r)-F (l++b::r)|≤c) :
    expect p n (fun xs=>if expect p n F+u≤F xs then 1 else 0)≤Real.exp (-(2*u^2)/((n:ℝ)*c^2)) := by
  apply chernoff p hp hn F hc hu
  intro t
  exact tensorize p hp total t c _ (fun g osc=>Hoeffding.finite_mgf p g hp total osc t) n F bounded

end MostLikelyDelaunay.Differences
