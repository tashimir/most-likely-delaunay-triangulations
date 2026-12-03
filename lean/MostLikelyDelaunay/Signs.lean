-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Cycles
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Signs

open MostLikelyDelaunay.Cycles

variable {Q Ω : Type*} [Fintype Q] [MeasurableSpace Ω]

theorem signedMoment_eq_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (readout : Ω → Q → Bool) (hm : Measurable readout) (s : Q → Bool) (A : Finset Q) :
    signedMoment (fun t => (μ.map readout).real {t}) s A =
      ∫ ω, ∏ q ∈ A, signPair (s q) (readout ω q) ∂μ := by
  classical
  let f : (Q → Bool) → ℝ := fun t => ∏ q ∈ A, signPair (s q) (t q)
  have hf : Integrable f (μ.map readout) := Integrable.of_finite
  calc
    signedMoment (fun t => (μ.map readout).real {t}) s A =
        ∫ t, f t ∂(μ.map readout) := by
          rw [integral_fintype hf]
          simp only [signedMoment, smul_eq_mul, f]
    _ = _ := integral_map hm.aemeasurable hf.aestronglyMeasurable

theorem prob_from_signedMoments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (readout : Ω → Q → Bool) (hm : Measurable readout) (s : Q → Bool) :
    (∑ A ∈ (Finset.univ : Finset Q).powerset,
      ∫ ω, ∏ q ∈ A, signPair (s q) (readout ω q) ∂μ) =
      (2 : ℝ) ^ Fintype.card Q * μ.real (readout ⁻¹' {s}) := by
  classical
  simp_rw [← signedMoment_eq_integral μ readout hm]
  rw [sum_signedMoment, map_measureReal_apply hm (MeasurableSet.singleton s)]

theorem bridgeFree_integral_expansion {V : Type*} [Fintype V] {C : V → Type*}
    [∀ v, Fintype (C v)] {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : (v : V) → Measure (X v)) [∀ v, IsProbabilityMeasure (μ v)]
    (test : (v : V) → X v → C v → Bool) (hm : ∀ v q, Measurable (fun x => test v x q))
    (s : Sigma C → Bool) :
    (∑ A ∈ (Finset.univ : Finset (Sigma C)).powerset,
      ∫ x, ∏ q ∈ A, signPair (s q) (cycleReadout test x q) ∂Measure.pi μ) =
      ∏ v, cycleFactor μ test s v := by
  classical
  have hmass : bridgeFreeMass μ test =
      fun t => ((Measure.pi μ).map (cycleReadout test)).real {t} := by
    funext t
    exact bridgeFreeMass_eq_map_singleton μ test hm t
  rw [← bridgeFree_expansion μ test s, hmass]
  simp_rw [signedMoment_eq_integral _ _ (measurable_cycleReadout test hm)]

end MostLikelyDelaunay.Signs
