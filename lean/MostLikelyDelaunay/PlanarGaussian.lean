-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.RadialHardness
import MostLikelyDelaunay.NormalCDF
import MostLikelyDelaunay.LogConfinementMoment

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MostLikelyDelaunay.PlanarGaussian
noncomputable section

private abbrev normal := gaussianReal 0 1
private abbrev plane := Complex.measurableEquivRealProd.symm

def law : Measure ℂ := (normal.prod normal).map plane

instance : IsProbabilityMeasure law :=
  (Measure.isProbabilityMeasure_map_iff plane.measurable.aemeasurable).mpr inferInstance

def density (z : ℂ) : ℝ := NormalCDF.alpha ^ 2 * Real.exp (-(‖z‖ ^ 2) / 2)

theorem measurable_density : Measurable density := by unfold density; fun_prop

theorem density_nonneg (z : ℂ) : 0 ≤ density z := by unfold density; positivity

theorem density_bound (z : ℂ) : density z ≤ NormalCDF.alpha ^ 2 := by
  unfold density
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖]))

theorem radial (z w : ℂ) (h : ‖z‖ = ‖w‖) : density z = density w := by simp [density,h]

private theorem density_pair (p : ℝ × ℝ) :
    gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 = ENNReal.ofReal (density (plane p)) := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [NormalCDF.density, NormalCDF.density]
  unfold density
  rw [Complex.sq_norm, Complex.normSq_apply]
  change _ = _ * Real.exp (- (p.1 * p.1 + p.2 * p.2) / 2)
  rw [show -(p.1 * p.1 + p.2 * p.2) / 2 = -(p.1^2)/2 + -(p.2^2)/2 by ring, Real.exp_add]
  ring

theorem law_eq_withDensity : law = volume.withDensity (fun z => ENNReal.ofReal (density z)) := by
  ext1 s hs
  rw [law, Measure.map_apply plane.measurable hs, normal, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity, withDensity_apply _ (plane.measurable hs), withDensity_apply _ hs,
    ← Measure.volume_eq_prod]
  · simp_rw [density_pair]
    exact Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage hs
      (measurable_density.ennreal_ofReal)
  all_goals exact measurable_gaussianPDF _ _

private theorem integrable_abs : Integrable (fun x : ℝ => |x|) normal := by
  have plus := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have minus := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  apply (plus.add minus).mono' (by fun_prop)
  filter_upwards with x
  change ‖|x|‖ ≤ Real.exp (1*x) + Real.exp (-1*x)
  simp only [Real.norm_eq_abs,abs_abs,one_mul, neg_one_mul]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]; linarith [Real.add_one_le_exp (-x), Real.exp_pos x]

theorem tail : LogConfinement.TailLaw (LogConfinement.tail law norm) := by
  apply LogConfinement.moment_to_tail law norm_nonneg
  refine ⟨1, one_pos, ?_⟩
  simp only [Real.rpow_one]
  have m : Measurable (fun z : ℂ => Real.log (1+‖z‖)) :=
    Real.measurable_log.comp (measurable_const.add continuous_norm.measurable)
  apply (integrable_map_measure m.aestronglyMeasurable plane.measurable.aemeasurable).mpr
  apply ((integrable_abs.comp_fst normal).add (integrable_abs.comp_snd normal)).mono'
    ((m.comp plane.measurable).aestronglyMeasurable)
  filter_upwards with p
  change ‖Real.log (1+‖plane p‖)‖ ≤ |p.1| + |p.2|
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg (plane p)]))]
  exact (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1+‖plane p‖ by positivity)] :
    Real.log (1+‖plane p‖) ≤ ‖plane p‖).trans (Complex.norm_le_abs_re_add_abs_im _)

open SingleSchedule Reduction DecoderBits DecoderFaces RadialCorrectness
open Preprocessing Specification OraclePrograms GraphShape GridEdgeListProducer
open RadialHardness FaceCost
open scoped DictPrimitives

theorem gaussian_one_call_reduction :
    ∃ (F : Constants) (C k : ℕ), ∀ g : Graph,
      let p := prepare F g.raw
      let Q := semantic F g
      p.val.1 = List.ofFn Q.centres ∧ Function.Injective Q.centres ∧
      GenericPosition.general (Finset.univ.image Q.centres) ∧
      width p.val + p.cost ≤ C * (bits g + 1)^k ∧
      ∀ oracle : Oracle, ModalReply law Q (oracle p.val.1) →
        let prog := reduction F g.raw
        calls oracle prog = 1 ∧ Original.maximum g.raw (evaluate oracle prog).val.toFinset ∧
        (evaluate oracle prog).cost ≤ C * (bits g + 1)^k :=
  radial_one_call_reduction law measurable_density density_nonneg density_bound radial law_eq_withDensity tail

end
end MostLikelyDelaunay.PlanarGaussian
