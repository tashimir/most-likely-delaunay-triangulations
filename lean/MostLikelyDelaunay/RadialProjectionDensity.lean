-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.RadialProjection
import MostLikelyDelaunay.RadialProjectionSlice
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.PolarCoord

open MeasureTheory Complex Set Filter
open scoped ENNReal InnerProductSpace

namespace MostLikelyDelaunay.RadialProjection

noncomputable def density (ρ : ℝ → ℝ≥0∞) (x : ℝ) :=
  ∫⁻ y, ρ (radius x y)

private theorem measurable_plane {ρ : ℝ → ℝ≥0∞} (hm : Measurable ρ) :
    Measurable (fun p : ℝ × ℝ => ρ (radius p.1 p.2)) :=
  hm.comp (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable

theorem density_measurable {ρ : ℝ → ℝ≥0∞} (hm : Measurable ρ) : Measurable (density ρ) :=
  (measurable_plane hm).lintegral_prod_right'

theorem real_part_law {ρ : ℝ → ℝ≥0∞} (hm : Measurable ρ) :
    (law ρ).map Complex.re = volume.withDensity (density ρ) := by
  ext1 s hs
  rw [Measure.map_apply Complex.continuous_re.measurable hs,law,
    withDensity_apply _ (Complex.continuous_re.measurable hs),withDensity_apply _ hs]
  let F := fun p : ℝ × ℝ => ρ (radius p.1 p.2)
  have mp := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
    (hs.prod MeasurableSet.univ) (measurable_plane hm)
  have eq : Complex.measurableEquivRealProd ⁻¹' (s ×ˢ univ) = Complex.re ⁻¹' s := by
    ext z; change (z.re∈s ∧ z.im∈univ) ↔ z.re∈s; simp
  have rad (z : ℂ) : radius z.re z.im=‖z‖ := by simp [radius,Complex.norm_def,Complex.normSq_apply,pow_two]
  rw [eq] at mp
  change (∫⁻ z in Complex.re ⁻¹' s, ρ (radius z.re z.im)) = _ at mp
  simp only [rad] at mp
  refine mp.trans ?_
  change (∫⁻ p in s ×ˢ univ, F p ∂(volume : Measure (ℝ × ℝ))) = _
  rw [Measure.volume_eq_prod,← Measure.restrict_prod_eq_prod_univ]
  exact lintegral_prod F (measurable_plane hm).aemeasurable

theorem weighted_finite {φ : ℝ → ℝ} (hm : Measurable φ) (nonneg : ∀ r,0≤φ r)
    [IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r)))] :
    weighted (fun r => ENNReal.ofReal (φ r)) < ∞ := by
  have mass := measure_univ (μ:=law (fun r => ENNReal.ofReal (φ r)))
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at mass
  have hi : Integrable (fun z : ℂ => φ ‖z‖) := by
    refine ⟨(hm.comp continuous_norm.measurable).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all volume (fun z : ℂ => nonneg ‖z‖))).2
    rw [mass]; exact ENNReal.one_lt_top
  have rad := (integrable_fun_norm_addHaar (volume : Measure ℂ) (f:=φ)).1 hi
  have hd : Module.finrank ℝ ℂ = 2 := by rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  have int : IntegrableOn (fun r : ℝ => r*φ r) (Ioi 0) := by
    simpa only [hd,Nat.reduceSub,pow_one,smul_eq_mul] using rad
  have fin := (hasFiniteIntegral_iff_ofReal (f:=fun r : ℝ => r*φ r)
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun r hr => mul_nonneg (le_of_lt hr) (nonneg r)))).1 int.2
  unfold weighted
  apply lt_of_le_of_lt _ fin
  apply lintegral_mono_ae
  exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr => (ENNReal.ofReal_mul (le_of_lt hr)).symm.le

end MostLikelyDelaunay.RadialProjection
