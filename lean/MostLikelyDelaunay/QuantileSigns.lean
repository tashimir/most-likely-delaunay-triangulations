-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.QuantilePredicates
import MostLikelyDelaunay.QuantileCoupling

open MeasureTheory Polynomial
open scoped BigOperators

namespace MostLikelyDelaunay.QuantileSigns

noncomputable def sign (x : ℝ) : ℤ := if x<0 then -1 else if x=0 then 0 else 1

theorem zero_between {x y : ℝ} (different : sign x≠sign y) : 0∈Set.uIcc x y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy
  all_goals first
    | exact Set.left_mem_uIcc
    | exact Set.right_mem_uIcc
    | exact Set.mem_uIcc_of_le hx.le hy.le
    | exact Set.mem_uIcc_of_ge hy.le hx.le
    | exfalso; apply different; simp_all [sign, lt_asymm, ne_of_gt]

theorem sign_crossing (p : Polynomial ℝ) {x y : ℝ}
    (changes : sign (p.eval x) ≠ sign (p.eval y)) :
    ∃ z∈Set.uIcc x y, p.eval z=0 :=
  intermediate_value_uIcc p.continuous.continuousOn (zero_between changes)

theorem scalar_predicates {q : ℕ} {T I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (bin : ℝ → Fin q) (mono : Monotone bin) (rep : Fin q → ℝ) (inside : ∀ j, bin (rep j)=j)
    (uniform : ∀ j, μ.real {x | bin x=j}≤1/(q:ℝ))
    (out : ℝ → T) (p : I → Polynomial ℝ)
    (constant_zero : ∀ i, p i=0 → ∀ x y, out x=out y)
    (read : ∀ x y, (∀ i, sign ((p i).eval x)=sign ((p i).eval y)) → out x=out y) :
    μ.real {x | out x ≠ out (rep (bin x))}≤(∑ i, ((p i).natDegree:ℝ))/q := by
  classical
  by_cases zero : ∃ i, p i=0
  · obtain ⟨i,hi⟩ := zero
    have eqn : {x | out x≠out (rep (bin x))}=∅ := by
      ext x; simp [constant_zero i hi x (rep (bin x))]
    rw [eqn,measureReal_empty]; positivity
  · push Not at zero
    obtain ⟨R,roots,bound⟩ := QuantilePredicates.critical_points p zero
    apply (QuantileCoupling.scalar_change μ bin mono rep inside uniform out R ?_).trans
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast bound
    · intro x changed
      by_contra! miss
      apply changed
      apply read
      intro i
      by_contra ne
      obtain ⟨z,hit,eqn⟩ := sign_crossing (p i) ne
      exact miss z ((roots z).2 ⟨i,eqn⟩) hit

end MostLikelyDelaunay.QuantileSigns
