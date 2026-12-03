-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.RadialProjectionScalar
import MostLikelyDelaunay.ProjectionTail
import MostLikelyDelaunay.LogConfinementProbability
import MostLikelyDelaunay.CandidateDecoding

open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace MostLikelyDelaunay.Probability

theorem radial_family (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {d : ℂ → ℝ} (hm : Measurable d) (pos : ∀ z,0≤d z) {M : ℝ} (cap : ∀ z,d z≤M)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → d z=d w)
    (density : ν=volume.withDensity (fun z => ENNReal.ofReal (d z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (μ : Measure ℝ) (P : IsProbabilityMeasure μ) (γ : ℚ), 0<γ ∧
      (∀ u : ℂ, ‖u‖=1 → MeasurePreserving (fun z => inner ℝ u z) ν μ) ∧
      @CandidateDecoding.PolynomialFamily μ P 2 γ := by
  let φ := fun r : ℝ => d (r:ℂ)
  have mφ : Measurable φ := hm.comp Complex.continuous_ofReal.measurable
  have eq : ν=RadialProjection.law (fun r => ENNReal.ofReal (φ r)) := by
    rw [density,RadialProjection.law]; congr 1; funext z
    rw [show d z=φ ‖z‖ from radial z _ (by simp)]
  have ip : IsProbabilityMeasure (RadialProjection.law (fun r => ENNReal.ofReal (φ r))) := eq ▸ inferInstance
  obtain ⟨g,G,mg,bds,_,_,_,laws⟩ := RadialProjection.scalar_density mφ (fun r => pos _) (fun r => cap _)
  let μ:=ν.map Complex.re
  have hp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff Complex.continuous_re.measurable.aemeasurable).2 inferInstance
  obtain ⟨_,_,_,sym,proj⟩:=RadialProjection.of_planar_density hm pos cap radial ν density
  have one := proj (1:ℂ) (by simp)
  have sc : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    unfold μ; rw [←one.map_eq,eq]; exact laws 1 (by simp)
  obtain ⟨A,_,γ,hγ,ht⟩:=tail
  have transferred := ProjectionTail.projection_condition ν (1:ℂ) (by simp) ht
  rw [one.map_eq] at transferred
  exact ⟨μ,hp,γ,hγ,proj,CandidateDecoding.of_tail μ mg (fun x => (bds x).1) (fun x => (bds x).2)
    sc sym (by norm_num) (by positivity) (by exact_mod_cast hγ) transferred⟩

end MostLikelyDelaunay.Probability
