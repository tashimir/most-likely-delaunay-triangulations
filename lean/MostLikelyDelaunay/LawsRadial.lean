-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.WitnessGaussian
import MostLikelyDelaunay.RadialProjectionSharp
import MostLikelyDelaunay.LawsMoment
import MostLikelyDelaunay.HeavyTailsAdmissible

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.LawsRadial
open EllipticLaw WitnessGaussian RadialProjection

theorem lintegral_norm {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z : ℂ, φ ‖z‖ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi 0, ENNReal.ofReal r * φ r := by
  let S : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let f := fun r : ℝ => ENNReal.ofReal r * φ r
  have mf : Measurable f := measurable_id.ennreal_ofReal.mul hφ
  have pol := Complex.lintegral_comp_polarCoord_symm (fun z => φ ‖z‖)
  have same : ∀ p ∈ S, ENNReal.ofReal p.1 • φ ‖Complex.polarCoord.symm p‖ = f p.1 := by
    intro p hp; rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]; rfl
  change (∫⁻ p in S, _) = _ at pol
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) same] at pol
  rw [← pol]
  change (∫⁻ p in (Ioi (0:ℝ)) ×ˢ Ioo (-Real.pi) Real.pi, f p.1 ∂(volume : Measure (ℝ × ℝ))) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun p : ℝ × ℝ => f p.1) ((mf.comp measurable_fst).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul, lintegral_mul_const _ mf]
  exact mul_comm _ _

theorem law_univ {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    law ρ univ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi 0, ENNReal.ofReal r * ρ r := by
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_norm hρ]

theorem isProbability_law {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (h : ∫⁻ r in Ioi 0, ENNReal.ofReal r * ρ r = ENNReal.ofReal (2 * Real.pi)⁻¹) :
    IsProbabilityMeasure (law ρ) := by
  constructor
  rw [law_univ hρ, h, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), ENNReal.ofReal_one]

theorem law_radii {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) {A : Set ℝ} (hA : MeasurableSet A) :
    law ρ {z : ℂ | ‖z‖ ∈ A} =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi 0 ∩ A, ENNReal.ofReal r * ρ r := by
  have ms : MeasurableSet {z : ℂ | ‖z‖ ∈ A} := continuous_norm.measurable hA
  rw [law, withDensity_apply _ ms, ← lintegral_indicator ms]
  have e : ({z : ℂ | ‖z‖ ∈ A}.indicator fun z => ρ ‖z‖) = fun z => A.indicator ρ ‖z‖ := by
    funext z; rfl
  have e' : (fun r => ENNReal.ofReal r * A.indicator ρ r) = A.indicator (fun r => ENNReal.ofReal r * ρ r) := by
    funext r; by_cases hr : r ∈ A <;> simp [hr]
  rw [e, lintegral_norm (hρ.indicator hA), e', setLIntegral_indicator hA, inter_comm]

theorem law_outside {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) {R : ℝ} (hR : 0 ≤ R) :
    law ρ {z : ℂ | R < ‖z‖} = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi R, ENNReal.ofReal r * ρ r := by
  have h := law_radii hρ (measurableSet_Ioi : MeasurableSet (Ioi R))
  rwa [Ioi_inter_Ioi, max_eq_right hR] at h

theorem law_inside {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (R : ℝ) :
    law ρ {z : ℂ | ‖z‖ ≤ R} = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioc 0 R, ENNReal.ofReal r * ρ r := by
  have h := law_radii hρ (measurableSet_Iic : MeasurableSet (Iic R))
  rwa [Ioi_inter_Iic] at h

theorem lintegral_Ioc_rpow {s p : ℝ} (hs : 0 ≤ s) (hp : -1 < p) :
    ∫⁻ r in Ioc 0 s, ENNReal.ofReal (r ^ p) = ENNReal.ofReal (s ^ (p + 1) / (p + 1)) := by
  have ii : IntegrableOn (fun r : ℝ => r ^ p) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1 (intervalIntegral.intervalIntegrable_rpow' hp)
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] fun r : ℝ => r ^ p :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => Real.rpow_nonneg hr.1.le p
  rw [← ofReal_integral_eq_lintegral_ofReal ii nn, ← intervalIntegral.integral_of_le hs,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

theorem rotationInvariant_law {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) : RotationInvariant (law ρ) :=
  fun u hu => RadialProjection.preserves ρ hρ (unitRotation u hu)

theorem projection_law {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    projection (law ρ) = volume.withDensity (RadialProjection.density ρ) := by
  have re : (fun z : ℂ => inner ℝ (1:ℂ) z) = Complex.re := by
    funext z; change (z * star (1:ℂ)).re = z.re; simp
  unfold projection
  rw [re, real_part_law hρ]

theorem elliptic_of_law {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) [IsProbabilityMeasure (law ρ)]
    {C : ℝ≥0∞} (hC : C ≠ ∞) (bound : ∀ x, RadialProjection.density ρ x ≤ C)
    (tail : LogConfinement.TailLaw (LogConfinement.tail (law ρ) norm)) :
    EllipticHypotheses (law ρ) := by
  have top (x : ℝ) : RadialProjection.density ρ x ≠ ∞ := ne_top_of_le_ne_top hC (bound x)
  refine ⟨inferInstance, rotationInvariant_law hρ,
    ⟨fun x => (RadialProjection.density ρ x).toReal, C.toReal, (density_measurable hρ).ennreal_toReal,
      fun x => ENNReal.toReal_nonneg, fun x => ENNReal.toReal_mono hC (bound x), ?_⟩, tail⟩
  rw [projection_law hρ]
  congr 1
  funext x
  exact (ENNReal.ofReal_toReal (top x)).symm

theorem projection_of_radial (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ → ℝ}
    (hm : Measurable f) (pos : ∀ z, 0 ≤ f z) {K : ℝ} (cap : ∀ z, f z ≤ K)
    (radial : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (hd : ν = volume.withDensity (fun z => ENNReal.ofReal (f z))) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 2 * √(K / Real.pi)) ∧
      projection ν = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let φ := fun r : ℝ => f (r : ℂ)
  have mφ : Measurable φ := hm.comp Complex.continuous_ofReal.measurable
  let ρ := fun r => ENNReal.ofReal (φ r)
  have mr : Measurable ρ := mφ.ennreal_ofReal
  have eq : ν = law ρ := by
    rw [hd, law]; congr 1; funext z
    rw [show f z = φ ‖z‖ from radial z _ (by simp)]
  have : IsProbabilityMeasure (law ρ) := eq ▸ inferInstance
  have J := weighted_finite mφ (fun r => pos _)
  have top (x : ℝ) : RadialProjection.density ρ x ≠ ∞ :=
    ((slice_bound ρ mr (fun r => ENNReal.ofReal_le_ofReal (cap _)) x).trans_lt
      (by have := J.ne; finiteness)).ne
  refine ⟨fun x => (RadialProjection.density ρ x).toReal, (density_measurable mr).ennreal_toReal,
    fun x => ⟨ENNReal.toReal_nonneg, sharp_density_bound mφ (fun r => pos _) (fun r => cap _) x⟩, ?_⟩
  rw [eq, projection_law mr]
  congr 1
  funext x
  exact (ENNReal.ofReal_toReal (top x)).symm

theorem elliptic_of_radial {ν : Measure ℂ} (h : RadialHypotheses ν) : EllipticHypotheses ν := by
  have := h.probability
  obtain ⟨f, K, hm, pos, cap, radial, hd⟩ := h.density
  obtain ⟨g, mg, bd, pdf⟩ := projection_of_radial ν hm pos cap radial hd
  exact ⟨h.probability, rotationInvariant_of_radial ν hm radial hd,
    ⟨g, _, mg, fun x => (bd x).1, fun x => (bd x).2, pdf⟩, h.tail⟩

theorem admissible_of_radial {ν : Measure ℂ} (h : RadialHypotheses ν) :
    ∃ f : ℂ → ℝ, HeavyTailsAdmissible.Admissible ν f := by
  obtain ⟨f, K, hm, pos, cap, radial, hd⟩ := h.density
  exact ⟨f, ⟨h.probability, hm, pos, ⟨K, cap⟩, radial, hd, h.tail⟩⟩

theorem radial_of_profile {φ : ℝ → ℝ} (hm : Measurable φ) (pos : ∀ r, 0 ≤ φ r) {K : ℝ}
    (cap : ∀ r, φ r ≤ K) [IsProbabilityMeasure (law fun r => ENNReal.ofReal (φ r))]
    (tail : LogConfinement.TailLaw (LogConfinement.tail (law fun r => ENNReal.ofReal (φ r)) norm)) :
    RadialHypotheses (law fun r => ENNReal.ofReal (φ r)) :=
  ⟨inferInstance, ⟨fun z => φ ‖z‖, K, hm.comp continuous_norm.measurable, fun _ => pos _,
    fun _ => cap _, fun _ _ h => congrArg φ h, rfl⟩, tail⟩

theorem tail_of_support {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) [IsProbabilityMeasure (law ρ)]
    {R : ℝ} (hR : 0 ≤ R) (zero : ∀ r, R < r → ρ r = 0) :
    LogConfinement.TailLaw (LogConfinement.tail (law ρ) norm) := by
  apply LawsMoment.tail_of_bounded (law ρ) (R := R)
  rw [law_outside hρ hR]
  have e : ∫⁻ r in Ioi R, ENNReal.ofReal r * ρ r = ∫⁻ _ in Ioi R, 0 :=
    setLIntegral_congr_fun measurableSet_Ioi (fun r hr => by rw [zero r hr, mul_zero])
  rw [e, lintegral_zero, mul_zero]

end MostLikelyDelaunay.LawsRadial
