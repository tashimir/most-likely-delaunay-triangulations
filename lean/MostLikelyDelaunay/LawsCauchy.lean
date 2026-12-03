-- Supports "Heavy tails with finite logarithmic moments and no positive radial moment" in the paper.
import MostLikelyDelaunay.LawsRadial
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.LawsCauchy
open EllipticLaw WitnessGaussian RadialProjection SingleSchedule Relative

noncomputable section

def profile (r : ℝ) : ℝ := (2 * Real.pi)⁻¹ * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))

def cauchy : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (profile ‖z‖))

theorem measurable_profile : Measurable profile := by unfold profile; fun_prop

theorem profile_nonneg (r : ℝ) : 0 ≤ profile r := by unfold profile; positivity

theorem profile_le (r : ℝ) : profile r ≤ (2 * Real.pi)⁻¹ := by
  unfold profile
  have h : (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (by norm_num)
  calc (2 * Real.pi)⁻¹ * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (2 * Real.pi)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2 * Real.pi)⁻¹ := mul_one _

theorem cauchy_eq_law : cauchy = law (fun r => ENNReal.ofReal (profile r)) := rfl

private theorem hasDerivAt_primitive (r : ℝ) :
    HasDerivAt (fun r : ℝ => -(1 + r ^ 2) ^ (-(1 / 2 : ℝ))) (r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h2 := (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by positivity))).neg
  have e : -(1 / 2 : ℝ) - 1 = -(3 / 2) := by norm_num
  rw [e] at h2
  convert h2 using 1
  ring

private theorem tendsto_primitive :
    Tendsto (fun r : ℝ => -(1 + r ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp ht).neg
  simpa using h

private theorem continuous_primitive : Continuous (fun r : ℝ => -(1 + r ^ 2) ^ (-(1 / 2 : ℝ))) :=
  ((continuous_const.add (continuous_pow 2)).rpow_const
    (fun r => Or.inl (show (1:ℝ) + r ^ 2 ≠ 0 by positivity))).neg

private theorem integrand_nonneg {R : ℝ} (hR : 0 ≤ R) :
    ∀ r ∈ Ioi R, 0 ≤ r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) :=
  fun r hr => mul_nonneg (hR.trans (le_of_lt hr)) (Real.rpow_nonneg (by positivity) _)

theorem integral_tail {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Ioi R, r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + R ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (g' := fun r : ℝ => r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)))
    continuous_primitive.continuousWithinAt (fun r _ => hasDerivAt_primitive r)
    (integrand_nonneg hR) tendsto_primitive
  rw [h]
  ring

theorem lintegral_tail {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal r * ENNReal.ofReal (profile r) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (1 + R ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have int : IntegrableOn (fun r : ℝ => r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) (Ioi R) :=
    integrableOn_Ioi_deriv_of_nonneg continuous_primitive.continuousWithinAt
      (fun r _ => hasDerivAt_primitive r) (integrand_nonneg hR) tendsto_primitive
  have eq : ∀ r ∈ Ioi R, ENNReal.ofReal r * ENNReal.ofReal (profile r) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)))) := by
    intro r hr
    rw [← ENNReal.ofReal_mul (hR.trans (le_of_lt hr))]
    congr 1
    unfold profile
    ring
  have nn : 0 ≤ᵐ[volume.restrict (Ioi R)]
      fun r : ℝ => (2 * Real.pi)⁻¹ * (r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (by positivity) (integrand_nonneg hR r hr)
  rw [setLIntegral_congr_fun measurableSet_Ioi eq,
    ← ofReal_integral_eq_lintegral_ofReal (int.const_mul _) nn, integral_const_mul, integral_tail hR]

theorem cauchy_outside {R : ℝ} (hR : 0 ≤ R) :
    cauchy {z : ℂ | R < ‖z‖} = ENNReal.ofReal ((1 + R ^ 2) ^ (-(1 / 2 : ℝ))) := by
  rw [cauchy_eq_law, LawsRadial.law_outside measurable_profile.ennreal_ofReal hR,
    lintegral_tail hR, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]

instance : IsProbabilityMeasure cauchy := by
  rw [cauchy_eq_law]
  apply LawsRadial.isProbability_law measurable_profile.ennreal_ofReal
  have h := lintegral_tail (le_refl (0:ℝ))
  simpa using h

theorem cauchy_tail {R : ℝ} (hR : 0 ≤ R) :
    cauchy.real {z : ℂ | R < ‖z‖} = (1 + R ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [measureReal_def, cauchy_outside hR, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]

private theorem norm_rpow_le (z : ℂ) {a : ℝ} (ha : 0 ≤ a) : ‖z‖ ^ a ≤ (1 + ‖z‖ ^ 2) ^ (a / 2) := by
  have h2 : ‖z‖ ≤ (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.abs_le_sqrt (show ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 by linarith)
    rwa [abs_of_nonneg (norm_nonneg z)] at h
  calc ‖z‖ ^ a ≤ ((1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ)) ^ a := Real.rpow_le_rpow (norm_nonneg z) h2 ha
    _ = (1 + ‖z‖ ^ 2) ^ (a / 2) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        ring

theorem cauchy_moment {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Integrable (fun z : ℂ => ‖z‖ ^ a) cauchy := by
  have mρ : Measurable fun z : ℂ => ENNReal.ofReal (profile ‖z‖) :=
    (measurable_profile.comp continuous_norm.measurable).ennreal_ofReal
  rw [cauchy, integrable_withDensity_iff mρ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have key := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 3 - a)
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]; push_cast; linarith)
  refine (key.const_mul (2 * Real.pi)⁻¹).mono'
    (((continuous_norm.measurable.pow_const a).mul mρ.ennreal_toReal).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  have hp := profile_nonneg ‖z‖
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [ENNReal.toReal_ofReal hp, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) a) hp)]
  unfold profile
  calc ‖z‖ ^ a * ((2 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      ≤ (1 + ‖z‖ ^ 2) ^ (a / 2) * ((2 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (norm_rpow_le z ha) (by positivity)
    _ = (2 * Real.pi)⁻¹ * (1 + ‖z‖ ^ 2) ^ (-(3 - a) / 2) := by
        rw [mul_left_comm, ← Real.rpow_add hz]
        congr 2
        ring

theorem cauchy_tailLaw : LogConfinement.TailLaw (LogConfinement.tail cauchy norm) :=
  LawsMoment.tail_of_norm_moment cauchy (by norm_num : (0:ℝ) < 1 / 2)
    (cauchy_moment (by norm_num) (by norm_num))

theorem cauchy_radial : RadialHypotheses cauchy :=
  ⟨inferInstance, ⟨fun z => profile ‖z‖, (2 * Real.pi)⁻¹,
    measurable_profile.comp continuous_norm.measurable, fun _ => profile_nonneg _,
    fun _ => profile_le _, fun _ _ h => congrArg profile h, rfl⟩, cauchy_tailLaw⟩

theorem cauchy_admissible :
    HeavyTailsAdmissible.Admissible cauchy (fun z => profile ‖z‖) :=
  ⟨inferInstance, measurable_profile.comp continuous_norm.measurable, fun _ => profile_nonneg _,
    ⟨(2 * Real.pi)⁻¹, fun _ => profile_le _⟩, fun _ _ h => congrArg profile h, rfl, cauchy_tailLaw⟩

theorem cauchy_elliptic : EllipticHypotheses cauchy :=
  LawsRadial.elliptic_of_radial cauchy_radial

open Reduction DecoderBits DecoderFaces RadialCorrectness
open Preprocessing Specification OraclePrograms GraphShape GridEdgeListProducer
open RadialHardness FaceCost
open scoped DictPrimitives

theorem cauchy_one_call_reduction :
    ∃ (F : Constants) (C k : ℕ), ∀ g : Graph,
      let p := prepare F g.raw
      let Q := semantic F g
      p.val.1 = List.ofFn Q.centres ∧ Function.Injective Q.centres ∧
      GenericPosition.general (Finset.univ.image Q.centres) ∧
      width p.val + p.cost ≤ C * (bits g + 1)^k ∧
      ∀ oracle : Oracle, ModalReply cauchy Q (oracle p.val.1) →
        let prog := reduction F g.raw
        calls oracle prog = 1 ∧ Original.maximum g.raw (evaluate oracle prog).val.toFinset ∧
        (evaluate oracle prog).cost ≤ C * (bits g + 1)^k :=
  radial_one_call_reduction cauchy (measurable_profile.comp continuous_norm.measurable) (fun _ => profile_nonneg _)
    (fun _ => profile_le _) (fun _ _ h => congrArg profile h) rfl cauchy_tailLaw

theorem cauchy_factor :
    (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt cauchy (fun _ => c) F k C d) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt cauchy (fraction ε) F k C d) :=
  ⟨fun _ hc lc => constant_factor_of_hypotheses cauchy_radial hc lc,
    fun _ hε lε => decaying_factor_of_hypotheses cauchy_radial hε lε⟩

end

end MostLikelyDelaunay.LawsCauchy
