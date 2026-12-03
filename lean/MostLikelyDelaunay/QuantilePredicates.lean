-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.IncirclePolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace MostLikelyDelaunay.QuantilePredicates

open IncirclePolynomial Polynomial

noncomputable def moving (a d : Point) (u : ℝ) : Point := (a.1+u*d.1,a.2+u*d.2)

noncomputable def orientationLine (a d b c : Point) : Polynomial ℝ :=
  C (orient a b c) + C (orient (moving a d 1) b c-orient a b c)*X

theorem orientation_eval (a d b c : Point) (u : ℝ) :
    (orientationLine a d b c).eval u=orient (moving a d u) b c := by
  simp [orientationLine,moving,orient]; ring

theorem orientation_degree (a d b c : Point) : (orientationLine a d b c).natDegree≤1 := by
  unfold orientationLine
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_C]; decide
  · compute_degree

noncomputable def incircleLine (a d b c e : Point) : Polynomial ℝ :=
  let g := fun u => incircle (moving a d u) b c e
  C (g 0) + C ((g 1-g (-1))/2)*X + C ((g 1+g (-1))/2-g 0)*X^2

theorem incircle_eval (a d b c e : Point) (u : ℝ) :
    (incircleLine a d b c e).eval u=incircle (moving a d u) b c e := by
  simp [incircleLine,moving,incircle,orient,normSq]; ring

theorem incircle_degree (a d b c e : Point) : (incircleLine a d b c e).natDegree≤2 := by
  unfold incircleLine
  dsimp only
  compute_degree

theorem critical_points {I : Type*} [Fintype I] (p : I → Polynomial ℝ)
    (nonzero : ∀ i, p i≠0) :
    ∃ R : Finset ℝ, (∀ u, u∈R ↔ ∃ i, (p i).eval u=0) ∧ R.card≤∑ i,(p i).natDegree := by
  classical
  let R := Finset.univ.biUnion (fun i => (p i).roots.toFinset)
  refine ⟨R,?_,?_⟩
  · intro u
    simp [R,Polynomial.mem_roots (nonzero _),Polynomial.IsRoot]
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)))

end MostLikelyDelaunay.QuantilePredicates
