-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.RadialProjectionDensity

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.RadialProjection

theorem polar_normalization {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) [IsProbabilityMeasure (law ρ)] :
    weighted ρ * ENNReal.ofReal (2*Real.pi) = 1 := by
  let S : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let f := fun r : ℝ => ENNReal.ofReal r * ρ r
  have mf : Measurable f := measurable_id.ennreal_ofReal.mul hρ
  have mass := measure_univ (μ:=law ρ)
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at mass
  have pol := Complex.lintegral_comp_polarCoord_symm (fun z => ρ ‖z‖)
  rw [mass] at pol
  have same : ∀ p ∈ S, ENNReal.ofReal p.1 • ρ ‖Complex.polarCoord.symm p‖=f p.1 := by
    intro p hp; rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]; rfl
  change (∫⁻ p in S, _) = 1 at pol
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) same] at pol
  change (∫⁻ p in (Ioi (0:ℝ)) ×ˢ Ioo (-Real.pi) Real.pi, f p.1 ∂(volume:Measure (ℝ×ℝ)))=1 at pol
  rw [Measure.volume_eq_prod,setLIntegral_prod (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) (fun p : ℝ × ℝ => f p.1) ((mf.comp measurable_fst).aemeasurable)] at pol
  change (∫⁻ r in Ioi (0:ℝ), f r) * ENNReal.ofReal (2*Real.pi)=1
  simpa only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_neg_eq_add,
    ←two_mul,lintegral_mul_const _ mf] using pol

end MostLikelyDelaunay.RadialProjection
