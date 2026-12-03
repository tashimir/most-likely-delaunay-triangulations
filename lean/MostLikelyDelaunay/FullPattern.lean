-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.PartialReadout

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FullPattern

def flatten {Ω B : Type*} {C : B → Type*} (f : ∀ b, Ω → C b → Bool) (x : Ω) (j : Sigma C) : Bool :=
  f j.1 x j.2

theorem measurable_flatten {Ω B : Type*} [MeasurableSpace Ω] {C : B → Type*}
    (f : ∀ b, Ω → C b → Bool) (hf : ∀ b, Measurable (f b)) : Measurable (flatten f) :=
  Measurable.of_eval fun j => (measurable_pi_apply j.2).comp (hf j.1)

theorem mass {Ω B : Type*} [MeasurableSpace Ω] [Fintype B] {C : B → Type*} [∀ b,Fintype (C b)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ∀ b, Ω → C b → Bool) (ind : iIndepFun f μ)
    (s : Sigma C → Bool) :
    μ.real ((flatten f) ⁻¹' {s}) = ∏ b, μ.real ((f b) ⁻¹' {fun i => s ⟨b,i⟩}) := by
  classical
  let A (b : B) : Set (C b → Bool) := {fun i => s ⟨b,i⟩}
  have h := ind.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun _ _ => measurableSet_singleton _)
  have heq : (⋂ b ∈ (Finset.univ : Finset B), (f b) ⁻¹' A b) = (flatten f) ⁻¹' {s} := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_univ,true_implies,Set.mem_preimage,Set.mem_singleton_iff,A]
    exact ⟨fun h => funext (fun ⟨b,i⟩ => congrFun (h b) i), fun h b => funext (fun i => congrFun h ⟨b,i⟩)⟩
  rw [heq] at h
  simpa only [measureReal_def,ENNReal.toReal_prod] using congrArg ENNReal.toReal h

theorem modal_floor {Ω Q : Type*} [MeasurableSpace Ω] [Fintype Q] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Q → Bool) (hf : Measurable f) {P : ℝ} (cap : ∀ s, μ.real (f ⁻¹' {s}) ≤ P) :
    1/(2:ℝ)^Fintype.card Q ≤ P := by
  classical
  have total := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ : Finset (Q → Bool))
    (fun s _ => hf (measurableSet_singleton s))
  simp only [Finset.coe_univ,Set.preimage_univ,probReal_univ] at total
  apply (div_le_iff₀ (by positivity)).2
  have h := (Finset.sum_le_sum (s := (Finset.univ : Finset (Q → Bool))) fun s _ => cap s)
  rw [total] at h
  simpa [mul_comm] using h

end MostLikelyDelaunay.FullPattern
