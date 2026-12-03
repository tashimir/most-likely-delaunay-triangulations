-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.TypeEvents
import MostLikelyDelaunay.QuantileSigns

namespace MostLikelyDelaunay.TypeClassifier
open MeasureTheory StabilityFaces StabilityGeneric IncirclePolynomial QuantileSigns
open Reduction

abbrev Orients (n : ℕ) := Fin n → Fin n → Fin n → ℤ
abbrev Incircles (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℤ

noncomputable def signature {n : ℕ} (p : Sites (Fin n)) : Orients n × Incircles n :=
  (fun a b c => sign (area p a b c),fun a b c j => sign (test p a b c j))

noncomputable def fromSigns {n : ℕ} (s : Orients n × Incircles n) : Option (Faces n) := by
  classical
  exact if (∀ a b c,a≠b → a≠c → b≠c → s.1 a b c≠0) ∧
    (∀ a b c j,a≠b → a≠c → a≠j → b≠c → b≠j → c≠j → s.2 a b c j≠0) then
    some (Finset.univ.filter fun F => ∃ a b c : Fin n,a≠b ∧ a≠c ∧ b≠c ∧ F={a,b,c} ∧
      ∀ j,s.1 a b c*s.2 a b c j≤0)
  else none

noncomputable def classify {n : ℕ} (p : Sites (Fin n)) := fromSigns (signature p)

private theorem nonzero (x : ℝ) : sign x ≠ 0 ↔ x ≠ 0 := by
  rcases lt_trichotomy x 0 with h|rfl|h <;> simp_all [sign,lt_asymm,ne_of_gt]; linarith

private theorem product (x y : ℝ) : sign x * sign y ≤ 0 ↔ x*y≤0 := by
  rcases lt_trichotomy x 0 with h|rfl|h <;> rcases lt_trichotomy y 0 with z|rfl|z <;>
    simp_all [sign,ne_of_gt,lt_asymm,←not_lt,mul_pos_iff]

open Classical in
theorem geometric {n : ℕ} (p : Sites (Fin n)) :
    classify p = (if NoCollinear p ∧ NoCocircular p then some (LocalFaces.labelledTriangles p Finset.univ) else none) := by
  classical
  unfold classify fromSigns signature
  simp only [nonzero]
  split
  · rename_i g
    simp only [show NoCollinear p ∧ NoCocircular p from g]
    congr 1
    ext F
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,product]
    constructor
    · rintro ⟨a,b,c,ab,ac,bc,rfl,h⟩
      exact (triangle_iff p (g.1 a b c ab ac bc)).2 h
    · intro h
      obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp (Finset.mem_filter.mp h).2.1
      exact ⟨a,b,c,ab,ac,bc,rfl,(triangle_iff p (g.1 a b c ab ac bc)).1 h⟩
  · rename_i h
    simp only [show ¬(NoCollinear p ∧ NoCocircular p) from h,ite_false]

private theorem sign_measurable : Measurable sign := by
  unfold sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const)

theorem measurable {n : ℕ} [MeasurableSpace (Option (Faces n))] : Measurable (@classify n) := by
  apply (measurable_of_countable (fromSigns (n:=n))).comp
  apply Measurable.prodMk
  · apply Measurable.of_eval;intro a;apply Measurable.of_eval;intro b;apply Measurable.of_eval;intro c
    apply sign_measurable.comp
    unfold area orient
    fun_prop
  · apply Measurable.of_eval;intro a;apply Measurable.of_eval;intro b;apply Measurable.of_eval;intro c
    apply Measurable.of_eval;intro j
    apply sign_measurable.comp
    unfold test incircle orient normSq
    fun_prop

end MostLikelyDelaunay.TypeClassifier
