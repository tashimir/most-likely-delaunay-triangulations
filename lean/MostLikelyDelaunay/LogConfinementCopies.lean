-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.LogConfinementProbability
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set

namespace MostLikelyDelaunay.LogConfinement

theorem independent_copies {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} {Z : Fin n → Ω → E} (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hmarg : ∀ i, μ.map (Z i)=ν) {X : E → ℝ} (hX : Measurable X) (b : ℝ) :
    μ.real {ω | ∀ i, X (Z i ω) ≤ b}=allInside ν X n b := by
  let f := fun ω i => Z i ω
  have mf : Measurable f := Measurable.of_eval hm
  have eq : μ.map f=Measure.pi (fun _ : Fin n => ν) := by
    rw [show μ.map f = _ from hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable),funext hmarg]
  let A := {z : Fin n → E | ∀ i, X (z i)≤b}
  have ma : MeasurableSet A := by
    show MeasurableSet {z : Fin n → E | ∀ i, X (z i)≤b}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hX.comp (measurable_pi_apply i)) measurable_const
  change (μ (f ⁻¹' A)).toReal=((Measure.pi fun _ : Fin n => ν) A).toReal
  rw [← Measure.map_apply mf ma,eq]

end MostLikelyDelaunay.LogConfinement
