-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.SiteProjection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace

namespace MostLikelyDelaunay.RadialProjection

noncomputable def law (ρ : ℝ → ℝ≥0∞) : Measure ℂ :=
  volume.withDensity (fun z : ℂ => ρ ‖z‖)

theorem preserves (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (R : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving R (law ρ) (law ρ) := by
  have m := R.continuous.measurable
  refine ⟨m, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply m hs,law,withDensity_apply _ (m hs),withDensity_apply _ hs]
  have h := R.measurePreserving.setLIntegral_comp_preimage hs (hm.comp continuous_norm.measurable)
  simpa [Function.comp_def] using h

theorem common (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) {u v : ℂ} (h : ‖u‖=‖v‖) :
    (law ρ).map (fun z => inner ℝ v z) = (law ρ).map (fun z => inner ℝ u z) := by
  let R := (ℝ ∙ (u-v))ᗮ.reflection
  have hr : R u=v := Submodule.reflection_sub h
  rw [← hr]
  exact ProjectionTail.transported_projection _ R (preserves _ hm R) u

theorem symmetric (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (u : ℂ) :
    let μ := (law ρ).map (fun z => inner ℝ u z)
    MeasurePreserving (fun y : ℝ => -y) μ μ := by
  apply ProjectionTail.symmetric_projection
  exact preserves ρ hm (LinearIsometryEquiv.neg ℝ)

end MostLikelyDelaunay.RadialProjection
