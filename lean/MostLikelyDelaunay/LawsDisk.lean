-- Supports "Heavy tails with finite logarithmic moments and no positive radial moment" in the paper.
import MostLikelyDelaunay.LawsRadial
import Mathlib.Probability.ConditionalProbability

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MostLikelyDelaunay.LawsDisk
open EllipticLaw WitnessGaussian RadialProjection SingleSchedule Relative

noncomputable section

theorem lintegral_Ioc_id {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ r in Ioc 0 s, ENNReal.ofReal r = ENNReal.ofReal (s ^ 2 / 2) := by
  have ii : IntegrableOn (fun r : ℝ => r) (Ioc 0 s) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] fun r : ℝ => r :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal ii nn, ← intervalIntegral.integral_of_le hs, integral_id]
  norm_num

theorem volume_closedBall {s : ℝ} (hs : 0 ≤ s) :
    volume (Metric.closedBall (0:ℂ) s) = ENNReal.ofReal (Real.pi * s ^ 2) := by
  have h := LawsRadial.law_inside (ρ := fun _ => 1) measurable_const s
  have e1 : law (fun _ => (1:ℝ≥0∞)) = volume := by rw [law]; exact withDensity_one
  have e2 : {z : ℂ | ‖z‖ ≤ s} = Metric.closedBall 0 s := by
    ext z; rw [mem_closedBall_zero_iff]; rfl
  rw [e1, e2] at h
  rw [h]
  simp only [mul_one]
  rw [lintegral_Ioc_id hs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def diskProfile (s : ℝ) : ℝ → ℝ := (Iic s).indicator fun _ => (Real.pi * s ^ 2)⁻¹

def uniformDisk (s : ℝ) : Measure ℂ := volume[|Metric.closedBall (0:ℂ) s]

theorem measurable_diskProfile (s : ℝ) : Measurable (diskProfile s) :=
  measurable_const.indicator measurableSet_Iic

theorem diskProfile_nonneg (s r : ℝ) : 0 ≤ diskProfile s r := by
  unfold diskProfile
  rw [indicator_apply]
  split_ifs
  · positivity
  · exact le_rfl

theorem diskProfile_le (s r : ℝ) : diskProfile s r ≤ (Real.pi * s ^ 2)⁻¹ := by
  unfold diskProfile
  rw [indicator_apply]
  split_ifs
  · exact le_rfl
  · positivity

theorem uniformDisk_eq {s : ℝ} (hs : 0 < s) :
    uniformDisk s = volume.withDensity (fun z => ENNReal.ofReal (diskProfile s ‖z‖)) := by
  have hB : MeasurableSet (Metric.closedBall (0:ℂ) s) := Metric.isClosed_closedBall.measurableSet
  have e : (fun z : ℂ => ENNReal.ofReal (diskProfile s ‖z‖)) =
      (Metric.closedBall (0:ℂ) s).indicator (fun _ => ENNReal.ofReal (Real.pi * s ^ 2)⁻¹) := by
    classical
    funext z
    unfold diskProfile
    rw [indicator_apply, indicator_apply, mem_closedBall_zero_iff]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · exact ENNReal.ofReal_zero
  rw [e, withDensity_indicator hB, withDensity_const, uniformDisk, ProbabilityTheory.cond,
    volume_closedBall hs.le, ENNReal.ofReal_inv_of_pos (by positivity)]

theorem uniformDisk_isProbability {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (uniformDisk s) := by
  constructor
  rw [uniformDisk, ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ,
    volume_closedBall hs.le, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top

theorem uniformDisk_outside (s : ℝ) : uniformDisk s {z : ℂ | s < ‖z‖} = 0 := by
  have hB : MeasurableSet (Metric.closedBall (0:ℂ) s) := Metric.isClosed_closedBall.measurableSet
  have sub : Metric.closedBall (0:ℂ) s ∩ {z : ℂ | s < ‖z‖} ⊆ ∅ := fun z hz => by
    have h1 : ‖z‖ ≤ s := mem_closedBall_zero_iff.1 hz.1
    exact absurd hz.2 (not_lt.2 h1)
  rw [uniformDisk, ProbabilityTheory.cond_apply hB, measure_mono_null sub measure_empty, mul_zero]

theorem uniformDisk_radial {s : ℝ} (hs : 0 < s) : RadialHypotheses (uniformDisk s) := by
  have := uniformDisk_isProbability hs
  exact ⟨this, ⟨fun z => diskProfile s ‖z‖, (Real.pi * s ^ 2)⁻¹,
    (measurable_diskProfile s).comp continuous_norm.measurable, fun _ => diskProfile_nonneg _ _,
    fun _ => diskProfile_le _ _, fun _ _ h => congrArg (diskProfile s) h, uniformDisk_eq hs⟩,
    LawsMoment.tail_of_bounded _ (uniformDisk_outside s)⟩

theorem uniformDisk_admissible {s : ℝ} (hs : 0 < s) :
    HeavyTailsAdmissible.Admissible (uniformDisk s) (fun z => diskProfile s ‖z‖) := by
  have := uniformDisk_isProbability hs
  exact ⟨this, (measurable_diskProfile s).comp continuous_norm.measurable,
    fun _ => diskProfile_nonneg _ _, ⟨(Real.pi * s ^ 2)⁻¹, fun _ => diskProfile_le _ _⟩,
    fun _ _ h => congrArg (diskProfile s) h, uniformDisk_eq hs,
    LawsMoment.tail_of_bounded _ (uniformDisk_outside s)⟩

theorem uniformDisk_elliptic {s : ℝ} (hs : 0 < s) : EllipticHypotheses (uniformDisk s) :=
  LawsRadial.elliptic_of_radial (uniformDisk_radial hs)

theorem uniformDisk_factor {s : ℝ} (hs : 0 < s) :
    (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt (uniformDisk s) (fun _ => c) F k C d) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt (uniformDisk s) (fraction ε) F k C d) :=
  ⟨fun _ hc lc => constant_factor_of_hypotheses (uniformDisk_radial hs) hc lc,
    fun _ hε lε => decaying_factor_of_hypotheses (uniformDisk_radial hs) hε lε⟩

end

end MostLikelyDelaunay.LawsDisk
