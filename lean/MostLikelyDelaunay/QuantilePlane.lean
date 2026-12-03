-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.QuantileSigns
import MostLikelyDelaunay.QuantileProduct

open MeasureTheory Polynomial
open scoped BigOperators

namespace MostLikelyDelaunay.QuantilePlane

open IncirclePolynomial QuantilePredicates QuantileProduct

structure Slice (n : ℕ) where
  origin : Point
  direction : Point
  pairs : Fin ((n-1).choose 2) → Point × Point
  triples : Fin ((n-1).choose 3) → Point × Point × Point

abbrev Tests (n : ℕ) := Fin ((n-1).choose 2) ⊕ Fin ((n-1).choose 3)

noncomputable def predicates {n : ℕ} (s : Slice n) : Tests n → Polynomial ℝ
  | .inl i => orientationLine s.origin s.direction (s.pairs i).1 (s.pairs i).2
  | .inr i => incircleLine s.origin s.direction (s.triples i).1 (s.triples i).2.1 (s.triples i).2.2

theorem degree_budget {n : ℕ} (s : Slice n) :
    ∑ i,(predicates s i).natDegree≤(n-1).choose 2+2*(n-1).choose 3 := by
  rw [Fintype.sum_sum_type]
  have one := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => orientation_degree s.origin s.direction (s.pairs i).1 (s.pairs i).2)
  have two := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => incircle_degree s.origin s.direction
    (s.triples i).1 (s.triples i).2.1 (s.triples i).2.2)
  simpa only [predicates,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,mul_comm 2] using Nat.add_le_add one two

structure Reads {T : Type*} {n : ℕ} (s : Slice n) (out : ℝ → T) : Prop where
  degenerate : ∀ i, predicates s i=0 → ∀ x y, out x=out y
  signs : ∀ x y, (∀ i, QuantileSigns.sign ((predicates s i).eval x)=
    QuantileSigns.sign ((predicates s i).eval y)) → out x=out y

theorem slice_roots {T : Type*} {n : ℕ} (s : Slice n) (out : ℝ → T) (h : Reads s out) :
    ∃ R : Finset ℝ, R.card≤(n-1).choose 2+2*(n-1).choose 3 ∧
      ∀ u v, out u≠out v → ∃ z∈R,z∈Set.uIcc u v := by
  classical
  by_cases zero : ∃ i, predicates s i=0
  · obtain ⟨i,hi⟩ := zero
    exact ⟨∅,by simp,fun u v ne => (ne (h.degenerate i hi u v)).elim⟩
  · push Not at zero
    obtain ⟨R,roots,size⟩ := critical_points (predicates s) zero
    refine ⟨R,size.trans (degree_budget s),?_⟩
    intro u v changed
    by_contra! miss
    apply changed
    apply h.signs
    intro i
    by_contra ne
    obtain ⟨z,hit,eqn⟩ := QuantileSigns.sign_crossing _ ne
    exact miss z ((roots z).2 ⟨i,eqn⟩) hit

theorem output_bound {d n q : ℕ} (coords : d+1=2*n) {T : Type*}
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (out : (Fin (d+1) → ℝ) → T) (mout : Measurable out)
    (bin : ℝ → Fin q) (mono : Monotone bin) (rep : Fin q → ℝ) (inside : ∀ j, bin (rep j)=j)
    (mr : Measurable (rep ∘ bin)) (uniform : ∀ j, μ.real {x | bin x=j}≤1/(q:ℝ))
    (slices : ∀ (i : Fin (d+1)) (y : Fin d → ℝ), ∃ s : Slice n, Reads s (fun u => out (insert i u y)))
    (E : Set T) :
    let ρ := Measure.pi (fun _ : Fin (d+1) => μ)
    |ρ.real (out ⁻¹' E)-ρ.real {x | out (fun i => rep (bin (x i)))∈E}|≤(n:ℝ)^4/q := by
  have bound := all_events μ out mout bin mono rep inside mr uniform ((n-1).choose 2+2*(n-1).choose 3) (by
    intro i y
    obtain ⟨s,hs⟩ := slices i y
    obtain ⟨R,count,find⟩ := slice_roots s _ hs
    exact ⟨R,count,fun u => find u _⟩) E
  dsimp only at bound ⊢
  apply bound.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [coords]
  have h := Nat.mul_le_mul_right n (QuantileCoupling.root_count n)
  have count : 2*n*((n-1).choose 2+2*(n-1).choose 3)≤n^4 := by nlinarith only [h]
  exact_mod_cast count

end MostLikelyDelaunay.QuantilePlane
