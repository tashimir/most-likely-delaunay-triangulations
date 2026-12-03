-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SliceIndices
import MostLikelyDelaunay.TypeClassifier

namespace MostLikelyDelaunay.SliceGeometry
open SliceIndices IncirclePolynomial QuantilePlane QuantilePredicates TypeClassifier
open StabilityFaces Reduction

noncomputable section

def positions {n : ℕ} (p : Fin n→Point) (t : Fin n) (o d : Point) (u : ℝ) :=
  Function.update p t (moving o d u)

def slice {n : ℕ} (p : Fin n→Point) (t : Fin n) (o d : Point) : Slice n where
  origin := o
  direction := d
  pairs i := (p (pair t i).1,p (pair t i).2)
  triples i := (p (triple t i).1,p (triple t i).2.1,p (triple t i).2.2)

theorem pair_good {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 2)) :
    let a := (pair t i).1
    let b := (pair t i).2
    t≠a ∧ t≠b ∧ a≠b := by
  obtain ⟨ab,h⟩ := pair_spec t i
  have z := (spec t 2 i).1
  rw [h] at z
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at z
  exact ⟨z.1,z.2,ab⟩

theorem triple_good {n : ℕ} (t : Fin n) (i : Fin ((n-1).choose 3)) :
    let a := (triple t i).1
    let b := (triple t i).2.1
    let c := (triple t i).2.2
    t≠a ∧ t≠b ∧ t≠c ∧ a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨ab,ac,bc,h⟩ := triple_spec t i
  have z := (spec t 3 i).1
  rw [h] at z
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at z
  exact ⟨z.1,z.2.1,z.2.2,ab,ac,bc⟩

theorem pair_eval {n : ℕ} (p : Fin n→Point) (t : Fin n) (o d : Point) (u : ℝ) (i : Fin ((n-1).choose 2)) :
    let a := (pair t i).1
    let b := (pair t i).2
    (predicates (slice p t o d) (.inl i)).eval u = area (positions p t o d u) t a b := by
  obtain ⟨ta,tb,_⟩ := pair_good t i
  simp [predicates,slice,orientation_eval,area,positions,Function.update_of_ne ta.symm,Function.update_of_ne tb.symm]

theorem triple_eval {n : ℕ} (p : Fin n→Point) (t : Fin n) (o d : Point) (u : ℝ) (i : Fin ((n-1).choose 3)) :
    let a := (triple t i).1
    let b := (triple t i).2.1
    let c := (triple t i).2.2
    (predicates (slice p t o d) (.inr i)).eval u = test (positions p t o d u) t a b c := by
  obtain ⟨ta,tb,tc,_,_,_⟩ := triple_good t i
  simp [predicates,slice,incircle_eval,test,positions,Function.update_of_ne ta.symm,
    Function.update_of_ne tb.symm,Function.update_of_ne tc.symm]

theorem flat {n : ℕ} (p : Fin n→Point) (t : Fin n) (o d : Point) (i : Tests n)
    (h : predicates (slice p t o d) i=0) (u : ℝ) : classify (positions p t o d u)=none := by
  rw [geometric]
  apply ite_eq_right
  intro g
  have z := congrArg (fun P : Polynomial ℝ => P.eval u) h
  simp only [Polynomial.eval_zero] at z
  cases i with
  | inl i =>
    have e := pair_eval p t o d u i
    obtain ⟨ta,tb,ab⟩ := pair_good t i
    exact g.1 t (pair t i).1 (pair t i).2 ta tb ab (e.symm.trans z)
  | inr i =>
    have e := triple_eval p t o d u i
    obtain ⟨ta,tb,tc,ab,ac,bc⟩ := triple_good t i
    exact g.2 t (triple t i).1 (triple t i).2.1 (triple t i).2.2 ta tb tc ab ac bc (e.symm.trans z)

end
end MostLikelyDelaunay.SliceGeometry
