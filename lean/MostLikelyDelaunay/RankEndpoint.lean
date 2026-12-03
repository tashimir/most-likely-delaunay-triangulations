-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankBridge

namespace MostLikelyDelaunay.RankEndpoint
open MeasureTheory Filter Reduction RankTypes RankOrbit
open CountingComparison RankPerturb RankGaussian
open scoped RankOrbit

theorem explicit_config {C : ℝ} (hc:1≤C) : ∀ᶠ n : ℕ in atTop, ∀ S : Faces n,
    1/((n.factorial:ℝ)*C^n)≤RankTypes.prob S →
    (n-1).factorial≤2*Nat.card (Orbit S) ∧
    (∀ T∈Orbit S,
      RationalMode.prob (means n) (Fallback.faces n)<RationalMode.prob (means n) T ∧
      RationalMode.prob (means n) (Fallback.faces n)<
        (6*(16*C)^n/(n-1).factorial)*RationalMode.prob (means n) T) ∧
    (∀ T,RationalMode.prob (means n) T<3/((n-1).factorial:ℝ)) :=by
  have cp : 0<C :=lt_of_lt_of_le zero_lt_one hc
  filter_upwards [thresholds hc,uniformly_close,eventually_ge_atTop 3,
    factorial_dominates 6 (16*C) (by norm_num) (by positivity) 1] with n gap close hn small
  intro S lower
  have pos : 0<RankTypes.prob S :=lt_of_lt_of_le (by positivity) lower
  have f:(0:ℝ)<n.factorial :=by positivity
  have g:(0:ℝ)<(n-1).factorial :=by positivity
  have ns:(0:ℝ)<n :=by exact_mod_cast (show 0<n by omega)
  have pred:((n-1).factorial:ℝ)*n=n.factorial :=by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    simp [Nat.factorial_succ,mul_comm]
  have decay : 6*(16*C)^n/(n-1).factorial < (1:ℝ) :=by
    rw [div_lt_one g]
    apply (mul_lt_mul_iff_left₀ ns).mp
    simp only [pow_one] at small
    nlinarith only [small,pred]
  have dist (T : Faces n) :=close T
  simp only [RankBridge.prob_zero,abs_le] at dist
  have mid :=RankParabola.rare n hn
  let z:=Fallback.faces n
  have centre : RationalMode.prob (means n) z<3*16^n/((n.factorial:ℝ)*(n-1).factorial) :=by
    have plus: 2*(16:ℝ)^n/(n.factorial*(n-1).factorial) + 16^n/(n.factorial*(n-1).factorial)=
      3*16^n/(n.factorial*(n-1).factorial) :=by ring
    linarith only [mid,gap.2.2.1,(dist z).2,plus]
  refine ⟨count_for_positive hn pos,?_,?_⟩
  · intro T belongs
    obtain ⟨h,eqn⟩:=belongs
    change relabel h S=T at eqn
    have same : RankTypes.prob T=RankTypes.prob S :=eqn ▸ invariant S h
    have half : 1/(2*(n.factorial:ℝ)*C^n)<RationalMode.prob (means n) T :=by
      have twice: 1/((n.factorial:ℝ)*C^n)=2*(1/(2*n.factorial*C^n)) :=by ring
      linarith only [lower,(dist T).1,gap.2.1,twice,same]
    have pr : 0<RationalMode.prob (means n) T :=lt_of_lt_of_le (by positivity) half.le
    have ratio : RationalMode.prob (means n) z<
        (6*(16*C)^n/(n-1).factorial)*RationalMode.prob (means n) T :=by
      calc _ < 3*16^n/((n.factorial:ℝ)*(n-1).factorial) :=centre
           _ = (6*(16*C)^n/(n-1).factorial)*(1/(2*(n.factorial:ℝ)*C^n)) :=by
                 rw [mul_pow]; field_simp; ring
           _ < _ :=mul_lt_mul_of_pos_left half (by positivity)
    exact ⟨ratio.trans (mul_lt_of_lt_one_left pr decay),ratio⟩
  · intro T
    have upper:=universal hn T
    have add: (2:ℝ)/(n-1).factorial + 1/(n-1).factorial=3/(n-1).factorial :=by ring
    linarith only [upper,(dist T).2,gap.2.2.2,add]

end MostLikelyDelaunay.RankEndpoint
