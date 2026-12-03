-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.TailScales
import Mathlib.Analysis.InnerProductSpace.Continuous

open MeasureTheory
open scoped InnerProductSpace

namespace MostLikelyDelaunay.ProjectionTail

theorem projection_condition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (n : E) (hn : ‖n‖ = 1) {C γ : ℝ}
    (tail : ∀ s : ℕ, 1 ≤ s → ν.real {z | (2:ℝ)^s < ‖z‖} ≤ C/(s:ℝ)^γ) :
    ∀ s : ℕ, 1 ≤ s → (ν.map (fun z => inner ℝ n z)).real {x | (2:ℝ)^s < |x|} ≤ C/(s:ℝ)^γ := by
  intro s hs
  have hm : Measurable (fun z : E => inner ℝ n z) :=
    (continuous_const.inner continuous_id).measurable
  exact (TailScales.projected_tail ν (fun z => inner ℝ n z) (fun z => ‖z‖) hm
    (fun z => by simpa only [hn,one_mul] using abs_real_inner_le_norm n z) ((2:ℝ)^s)).trans (tail s hs)

theorem transported_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) (R : E ≃ₗᵢ[ℝ] E)
    (hR : MeasurePreserving R ν ν) (n : E) :
    ν.map (fun z => inner ℝ (R n) z) = ν.map (fun z => inner ℝ n z) := by
  have hm : Measurable (fun z : E => inner ℝ (R n) z) := (continuous_const.inner continuous_id).measurable
  calc
    _ = (ν.map R).map (fun z => inner ℝ (R n) z) := by rw [hR.map_eq]
    _ = _ := by
      rw [Measure.map_map hm hR.measurable]
      congr 1
      funext z
      exact R.inner_map_map n z

theorem symmetric_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    (halfTurn : MeasurePreserving (fun z : E => -z) ν ν) (n : E) :
    let μ := ν.map (fun z => inner ℝ n z)
    MeasurePreserving (fun u : ℝ => -u) μ μ := by
  let f := fun z : E => inner ℝ n z
  have hm : Measurable f := (continuous_const.inner continuous_id).measurable
  refine ⟨measurable_neg, ?_⟩
  change (ν.map f).map (fun x : ℝ => -x) = ν.map f
  rw [Measure.map_map measurable_neg hm]
  have hh : (fun x : ℝ => -x) ∘ f = f ∘ (fun z : E => -z) := by
    funext z
    simp [f]
  rw [hh, ← Measure.map_map hm halfTurn.measurable, halfTurn.map_eq]

end MostLikelyDelaunay.ProjectionTail
