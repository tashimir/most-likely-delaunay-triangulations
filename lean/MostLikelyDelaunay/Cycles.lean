-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Cycles

noncomputable section

def signPair (s t : Bool) : ℝ := if s = t then 1 else -1

theorem character_sum {Q : Type*} [Fintype Q] (s t : Q → Bool) :
    (∑ A ∈ (Finset.univ : Finset Q).powerset, ∏ q ∈ A, signPair (s q) (t q)) =
      if s = t then (2 : ℝ) ^ Fintype.card Q else 0 := by
  classical
  rw [← Finset.prod_one_add]
  split_ifs with h
  · subst t
    simp [signPair, one_add_one_eq_two]
  · obtain ⟨q, hq⟩ : ∃ q, s q ≠ t q := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [signPair, hq])

def signedMoment {Q : Type*} [Fintype Q] (mass : (Q → Bool) → ℝ)
    (s : Q → Bool) (A : Finset Q) : ℝ := by
  classical
  exact ∑ t : Q → Bool, mass t * ∏ q ∈ A, signPair (s q) (t q)

theorem sum_signedMoment {Q : Type*} [Fintype Q] (mass : (Q → Bool) → ℝ)
    (s : Q → Bool) :
    (∑ A ∈ (Finset.univ : Finset Q).powerset, signedMoment mass s A) =
      (2 : ℝ) ^ Fintype.card Q * mass s := by
  classical
  unfold signedMoment
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, character_sum]
  simp [mul_ite, mul_comm]

variable {V : Type*} {C X : V → Type*}

def cycleEvent (test : (v : V) → X v → C v → Bool) (s : Sigma C → Bool)
    (v : V) : Set (X v) :=
  {x | ∀ q, test v x q = s ⟨v, q⟩}

def cycleReadout (test : (v : V) → X v → C v → Bool)
    (x : (v : V) → X v) (q : Sigma C) : Bool := test q.1 (x q.1) q.2

theorem measurable_cycleReadout [∀ v, MeasurableSpace (X v)] (test : (v : V) → X v → C v → Bool)
    (ht : ∀ v q, Measurable (fun x => test v x q)) : Measurable (cycleReadout test) :=
  measurable_pi_iff.mpr fun q => (ht q.1 q.2).comp (measurable_pi_apply q.1)

theorem preimage_cycleReadout_singleton (test : (v : V) → X v → C v → Bool)
    (s : Sigma C → Bool) :
    cycleReadout test ⁻¹' {s} = Set.univ.pi (cycleEvent test s) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
  constructor
  · intro h v q
    exact congrFun h ⟨v, q⟩
  · intro h
    funext ⟨v, q⟩
    exact h v q

variable [Fintype V] [∀ v, Fintype (C v)] [∀ v, MeasurableSpace (X v)]

def bridgeFreeMass (μ : (v : V) → Measure (X v))
    (test : (v : V) → X v → C v → Bool) (s : Sigma C → Bool) : ℝ :=
  ((Measure.pi μ) (Set.univ.pi (cycleEvent test s))).toReal

theorem bridgeFreeMass_eq_map_singleton (μ : (v : V) → Measure (X v))
    (test : (v : V) → X v → C v → Bool)
    (ht : ∀ v q, Measurable (fun x => test v x q)) (s : Sigma C → Bool) :
    bridgeFreeMass μ test s = (((Measure.pi μ).map (cycleReadout test)) {s}).toReal := by
  rw [Measure.map_apply (measurable_cycleReadout test ht) (measurableSet_singleton s),
    preimage_cycleReadout_singleton]
  rfl

def cycleFactor (μ : (v : V) → Measure (X v))
    (test : (v : V) → X v → C v → Bool) (s : Sigma C → Bool) (v : V) : ℝ :=
  (2 : ℝ) ^ Fintype.card (C v) * (μ v (cycleEvent test s v)).toReal

theorem cycleFactor_eq_global_marginal (μ : (v : V) → Measure (X v))
    [∀ v, IsProbabilityMeasure (μ v)] (test : (v : V) → X v → C v → Bool)
    (ht : ∀ v q, Measurable (fun x => test v x q)) (s : Sigma C → Bool) (v : V) :
    cycleFactor μ test s v = (2 : ℝ) ^ Fintype.card (C v) *
      ((Measure.pi μ) ((Function.eval v) ⁻¹' cycleEvent test s v)).toReal := by
  have hevent : cycleEvent test s v = (test v) ⁻¹' {fun q => s ⟨v, q⟩} := by
    ext x
    exact funext_iff.symm
  have hm : MeasurableSet (cycleEvent test s v) := by
    rw [hevent]
    exact (measurable_pi_iff.mpr (ht v)) (measurableSet_singleton _)
  rw [← Measure.map_apply (measurable_pi_apply v) hm, (measurePreserving_eval μ v).map_eq]
  rfl

theorem bridgeFree_expansion (μ : (v : V) → Measure (X v)) [∀ v, IsProbabilityMeasure (μ v)]
    (test : (v : V) → X v → C v → Bool) (s : Sigma C → Bool) :
    (∑ A ∈ (Finset.univ : Finset (Sigma C)).powerset,
        signedMoment (bridgeFreeMass μ test) s A) = ∏ v, cycleFactor μ test s v := by
  classical
  rw [sum_signedMoment]
  simp only [bridgeFreeMass, cycleFactor, Measure.pi_pi, ENNReal.toReal_prod,
    Fintype.card_sigma, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end

end MostLikelyDelaunay.Cycles
