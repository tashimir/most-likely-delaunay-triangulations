-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace MostLikelyDelaunay.LineDensity

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

abbrev Vector (n : ℕ) := Fin n → ℝ

def cone (n : ℕ) : Set (Vector n) := {x | StrictMono x}

theorem measurable_cone (n : ℕ) : MeasurableSet (cone n) := by
  have h : cone n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i<j), {x : Vector n | x i<x j} := by
    ext x; simp only [cone, Set.mem_ofPred_eq,Set.mem_iInter]; rfl
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

def joint {n} (d : Vector n) (v : ℝ≥0) : Measure (Vector n) :=
  Measure.pi fun i => gaussianReal (d i) v

def density {n} (d : Vector n) (v : ℝ≥0) (x : Vector n) :=
  ∏ i, gaussianPDFReal (d i) v (x i)

theorem nonnegative {n} (d : Vector n) (v : ℝ≥0) (x : Vector n) : 0≤density d v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem integrable {n} (d : Vector n) (v : ℝ≥0) :
    Integrable (density d v) volume :=
  Integrable.fintype_prod fun i => integrable_gaussianPDFReal (d i) v

theorem joint_density {n} (d : Vector n) {v : ℝ≥0} (hv : v≠0) :
    joint d v = volume.withDensity (fun x => ENNReal.ofReal (density d v x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (integrable d v).restrict
      (ae_of_all _ (nonnegative d v))]
  change ENNReal.ofReal (∫ x, ∏ i, gaussianPDFReal (d i) v (x i)
    ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict (Set.univ.pi s))=_
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg (d i) v))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _ hv _).symm

def orderEvent {n} (π : Equiv.Perm (Fin n)) : Set (Vector n) := {x | StrictMono (x ∘ π)}

theorem measurable_event {n} (π : Equiv.Perm (Fin n)) : MeasurableSet (orderEvent π) :=
  (measurable_cone n).preimage (Measurable.of_eval fun i => measurable_pi_apply (π i))

def orderProbability {n} (d : Vector n) (v : ℝ≥0) (π : Equiv.Perm (Fin n)) :=
  (joint d v).real (orderEvent π)

theorem order_integral {n} (d : Vector n) {v : ℝ≥0} (hv : v≠0) (π : Equiv.Perm (Fin n)) :
    orderProbability d v π = ∫ x in cone n, density (d ∘ π) v x := by
  have mp := measurePreserving_piCongrLeft (α:=fun _ : Fin n => ℝ) (fun i => gaussianReal (d i) v) π
  have hp : joint d v (orderEvent π)=joint (d ∘ π) v (cone n) := by
    unfold joint
    rw [← mp.measure_preimage (measurable_event π).nullMeasurableSet]
    congr 1
    ext x
    change StrictMono (fun i => MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π x (π i)) ↔ StrictMono x
    simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  unfold orderProbability Measure.real
  rw [hp,joint_density _ hv,withDensity_apply _ (measurable_cone n),
    ← ofReal_integral_eq_lintegral_ofReal (integrable _ _).restrict
      (ae_of_all _ (nonnegative _ _)),ENNReal.toReal_ofReal (integral_nonneg (nonnegative _ _))]

end MostLikelyDelaunay.LineDensity

end
