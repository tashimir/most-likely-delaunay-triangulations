-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.LawsGaussian
import MostLikelyDelaunay.EllipticTail

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.LawsScaling
open EllipticLaw WitnessGaussian SingleSchedule Relative

noncomputable section

theorem map_smul_withDensity {c : ℝ} (hc : c ≠ 0) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    (volume.withDensity ρ).map (fun z : ℂ => c • z) =
      volume.withDensity (fun z => ENNReal.ofReal (c ^ 2)⁻¹ * ρ (c⁻¹ • z)) := by
  have hs : Measurable (fun z : ℂ => c • z) := (continuous_const_smul c).measurable
  have hg : Measurable (fun w : ℂ => ρ (c⁻¹ • w)) := hρ.comp (continuous_const_smul c⁻¹).measurable
  have hd : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have vol := Measure.map_addHaar_smul (volume : Measure ℂ) hc
  rw [hd, abs_of_nonneg (inv_nonneg.2 (sq_nonneg c))] at vol
  ext A hA
  have sub := setLIntegral_map (μ := (volume : Measure ℂ)) hA hg hs
  rw [vol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at sub
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at sub
  rw [Measure.map_apply hs hA, withDensity_apply _ (hs hA), withDensity_apply _ hA,
    lintegral_const_mul _ hg, ← sub]

theorem radial_smul {ν : Measure ℂ} (h : RadialHypotheses ν) {c : ℝ} (hc : c ≠ 0) :
    RadialHypotheses (ν.map (fun z : ℂ => c • z)) := by
  have := h.probability
  obtain ⟨f, K, hm, pos, cap, radial, hd⟩ := h.density
  have hs : Measurable (fun z : ℂ => c • z) := (continuous_const_smul c).measurable
  have hc2 : 0 ≤ (c ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg c)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance,
    ⟨fun z => (c ^ 2)⁻¹ * f (c⁻¹ • z), (c ^ 2)⁻¹ * K,
      measurable_const.mul (hm.comp (continuous_const_smul c⁻¹).measurable),
      fun _ => mul_nonneg hc2 (pos _), fun _ => mul_le_mul_of_nonneg_left (cap _) hc2,
      fun z w hzw => ?_, ?_⟩, ?_⟩
  · show (c ^ 2)⁻¹ * f (c⁻¹ • z) = (c ^ 2)⁻¹ * f (c⁻¹ • w)
    rw [radial (c⁻¹ • z) (c⁻¹ • w) (by rw [norm_smul, norm_smul, hzw])]
  · rw [hd, map_smul_withDensity hc hm.ennreal_ofReal]
    congr 1
    funext z
    rw [ENNReal.ofReal_mul hc2]
  · obtain ⟨C, _, γ, hγ, env⟩ := h.tail
    obtain ⟨D, hD, bound⟩ :=
      EllipticTail.same_exponent ν (c • ContinuousLinearMap.id ℝ ℂ) hγ env
    exact ⟨D, hD, γ, hγ, bound⟩

theorem map_smul_eq (Y : Measure ℂ) (M : ℂ ≃L[ℝ] ℂ) {c : ℝ} (hc : c ≠ 0) :
    ∃ M' : ℂ ≃L[ℝ] ℂ, (Y.map M).map (fun z : ℂ => c • z) = Y.map M' := by
  refine ⟨M.trans (LawsGaussian.lower c 0 c hc hc), ?_⟩
  have e : ⇑(M.trans (LawsGaussian.lower c 0 c hc hc)) = (fun z : ℂ => c • z) ∘ M := by
    funext z
    apply Complex.ext
    · simp [LawsGaussian.lower_apply]
    · simp [LawsGaussian.lower_apply]
  rw [e, Measure.map_map (continuous_const_smul c).measurable M.continuous.measurable]

theorem elliptic_reductions_smul {Y : Measure ℂ} (hY : EllipticHypotheses Y) (M : ℂ ≃L[ℝ] ℂ) {c : ℝ}
    (hc : c ≠ 0) :
    ∃ F : Constants,
      (∀ c' : ℝ, 0 < c' → c' ≤ 1 → ∃ k C d : ℕ,
        ReductionAt ((Y.map M).map (fun z : ℂ => c • z)) (fun _ => c') F k C d) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k C d : ℕ,
        ReductionAt ((Y.map M).map (fun z : ℂ => c • z)) (fraction ε) F k C d) := by
  obtain ⟨M', e⟩ := map_smul_eq Y M hc
  rw [e]
  exact elliptic_reductions_of_hypotheses hY M'

end

end MostLikelyDelaunay.LawsScaling
