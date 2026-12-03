-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.HeavyTailsCantor
import MostLikelyDelaunay.HeavyTailsArcsine
import MostLikelyDelaunay.HeavyTailsRadial
import MostLikelyDelaunay.EllipticHardness
import MostLikelyDelaunay.DensityNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.HeavyTailsSingular
open HeavyTailsCantor HeavyTailsArcsine

noncomputable def circleLaw : Measure ℂ := angleLaw.map (fun θ : ℝ => Complex.exp (θ * Complex.I))

noncomputable def singularLaw : Measure ℂ :=
  (cantorLaw.prod circleLaw).map (fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2)

private theorem mexp : Measurable (fun θ : ℝ => Complex.exp (θ * Complex.I)) :=
  (by fun_prop : Continuous (fun θ : ℝ => Complex.exp (θ * Complex.I))).measurable

private theorem mmul : Measurable (fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2) :=
  (by fun_prop : Continuous (fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2)).measurable

instance circleLaw_isProbability : IsProbabilityMeasure circleLaw :=
  (Measure.isProbabilityMeasure_map_iff mexp.aemeasurable).2 inferInstance

instance isProbability : IsProbabilityMeasure singularLaw :=
  (Measure.isProbabilityMeasure_map_iff mmul.aemeasurable).2 inferInstance

private theorem angle_invariant {P : Set ℝ} (hP : MeasurableSet P)
    (per : ∀ (k : ℤ) (x : ℝ), (k : ℝ) * (2 * Real.pi) + x ∈ P ↔ x ∈ P) (φ : ℝ) :
    angleLaw ((fun θ => θ + φ) ⁻¹' P) = angleLaw P := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hP' : MeasurableSet ((fun θ => θ + φ) ⁻¹' P) := (measurable_add_const φ) hP
  rw [angleLaw, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hP',
    Measure.restrict_apply hP]
  congr 1
  have e1 : (fun θ => θ + φ) ⁻¹' P ∩ Ioc (-Real.pi) Real.pi =
      (fun θ => θ + φ) ⁻¹' (P ∩ Ioc (-Real.pi + φ) (-Real.pi + φ + 2 * Real.pi)) := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  have fd := (isAddFundamentalDomain_Ioc h2π (-Real.pi + φ)).setLIntegral_eq
    (isAddFundamentalDomain_Ioc h2π (-Real.pi)) (P.indicator 1) (by
      intro g x
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 g.2
      have hg : g +ᵥ x = (k : ℝ) * (2 * Real.pi) + x := by rw [← zsmul_eq_mul, hk]; rfl
      rw [hg]
      by_cases hx : x ∈ P
      · rw [indicator_of_mem hx, indicator_of_mem ((per k x).2 hx)]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((per k x).1 h))])
  rw [lintegral_indicator_one hP, lintegral_indicator_one hP, Measure.restrict_apply hP,
    Measure.restrict_apply hP] at fd
  rw [e1, measure_preimage_add_right, fd, show -Real.pi + 2 * Real.pi = Real.pi by ring]

theorem circle_rotation (u : ℂ) (hu : ‖u‖ = 1) : circleLaw.map (fun z => u * z) = circleLaw := by
  obtain ⟨φ, rfl⟩ := (Complex.norm_eq_one_iff u).1 hu
  have mrot : Measurable (fun z : ℂ => Complex.exp (φ * Complex.I) * z) := measurable_const_mul _
  ext B hB
  rw [Measure.map_apply mrot hB, circleLaw, Measure.map_apply mexp hB, Measure.map_apply mexp (mrot hB)]
  set P := (fun θ : ℝ => Complex.exp (θ * Complex.I)) ⁻¹' B with hPdef
  have per : ∀ (k : ℤ) (x : ℝ), (k : ℝ) * (2 * Real.pi) + x ∈ P ↔ x ∈ P := by
    intro k x
    simp only [hPdef, mem_preimage]
    rw [show (((k : ℝ) * (2 * Real.pi) + x : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I) + x * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have shift : (fun θ : ℝ => Complex.exp (θ * Complex.I)) ⁻¹'
      ((fun z => Complex.exp (φ * Complex.I) * z) ⁻¹' B) = (fun θ => θ + φ) ⁻¹' P := by
    ext θ
    simp only [hPdef, mem_preimage]
    rw [show ((θ + φ : ℝ) : ℂ) * Complex.I = φ * Complex.I + θ * Complex.I by push_cast; ring,
      Complex.exp_add]
  rw [shift]
  exact angle_invariant (mexp hB) per φ

theorem rotationInvariant : EllipticLaw.RotationInvariant singularLaw := by
  intro u hu
  have mrot : Measurable (fun z : ℂ => u * z) := measurable_const_mul u
  refine ⟨mrot, ?_⟩
  rw [singularLaw, Measure.map_map mrot mmul]
  have e : (fun z : ℂ => u * z) ∘ (fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2) =
      (fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2) ∘ Prod.map id (fun z => u * z) := by
    funext p
    show u * (((1 + p.1 : ℝ) : ℂ) * p.2) = ((1 + p.1 : ℝ) : ℂ) * (u * p.2)
    ring
  rw [e, ← Measure.map_map mmul (measurable_id.prodMap mrot),
    ← Measure.map_prod_map _ _ measurable_id mrot, Measure.map_id, circle_rotation u hu]

theorem norm_mul_circle {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    ‖((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 + x := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]

theorem singularLaw_apply {S : Set ℂ} (hS : MeasurableSet S) :
    singularLaw S =
      ∫⁻ x, angleLaw {θ : ℝ | ((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∈ S} ∂cantorLaw := by
  rw [singularLaw, Measure.map_apply mmul hS, Measure.prod_apply (mmul hS)]
  congr 1
  funext x
  have hB : MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2) ⁻¹' S)) :=
    (by fun_prop : Measurable (fun w : ℂ => ((x, w) : ℝ × ℂ))) (mmul hS)
  rw [circleLaw, Measure.map_apply mexp hB]
  rfl

private theorem ae_unit : ∀ᵐ x ∂cantorLaw, x ∈ Icc (0:ℝ) 1 := ae_iff.2 support

noncomputable def projDensity (u : ℝ) : ℝ≥0∞ := ∫⁻ x, arcsine (1 + x) u ∂cantorLaw

theorem measurable_projDensity : Measurable projDensity :=
  (measurable_arcsine.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => ((1 + p.1, p.2) : ℝ × ℝ)))).lintegral_prod_left'

theorem projection_eq :
    EllipticLaw.projection singularLaw = volume.withDensity projDensity := by
  have one : (fun z : ℂ => inner ℝ (1:ℂ) z) = Complex.re := by
    funext z; change (z * star (1:ℂ)).re = z.re; simp
  rw [EllipticLaw.projection, one]
  ext A hA
  have hre := Complex.continuous_re.measurable hA
  rw [Measure.map_apply Complex.continuous_re.measurable hA, singularLaw_apply hre, withDensity_apply _ hA]
  have pt : ∀ᵐ x ∂cantorLaw,
      angleLaw {θ : ℝ | ((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∈ Complex.re ⁻¹' A} =
        ∫⁻ u in A, arcsine (1 + x) u := by
    filter_upwards [ae_unit] with x hx
    have e : {θ : ℝ | ((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∈ Complex.re ⁻¹' A} =
        {θ | (1 + x) * Real.cos θ ∈ A} := by
      ext θ
      simp only [mem_ofPred_eq, mem_preimage, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [e, angle_projection (by linarith [hx.1]) hA]
  rw [lintegral_congr_ae pt]
  have hm : Measurable (Function.uncurry fun (x u : ℝ) => arcsine (1 + x) u) :=
    measurable_arcsine.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => ((1 + p.1, p.2) : ℝ × ℝ)))
  exact lintegral_lintegral_swap hm.aemeasurable

theorem projDensity_le (u : ℝ) : projDensity u ≤ ENNReal.ofReal (15 / Real.pi) := by
  have pt : ∀ᵐ x ∂cantorLaw, arcsine (1 + x) u ≤ ENNReal.ofReal (1 / Real.pi) * invSqrt (|u| - 1) x := by
    filter_upwards [ae_unit] with x hx
    unfold arcsine invSqrt
    split_ifs with h1 h2
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hd : 0 < x - (|u| - 1) := by linarith
      have hle : x - (|u| - 1) ≤ (1 + x) ^ 2 - u ^ 2 := by
        have : (1 + x) ^ 2 - u ^ 2 = (1 + x - |u|) * (1 + x + |u|) := by rw [← sq_abs u]; ring
        rw [this]; nlinarith [mul_nonneg hd.le (add_nonneg hx.1 (abs_nonneg u))]
      have hs := Real.sqrt_le_sqrt hle
      have hs0 : 0 < Real.sqrt (x - (|u| - 1)) := Real.sqrt_pos.2 hd
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos Real.pi_pos hs0)
        (mul_le_mul_of_nonneg_left hs Real.pi_pos.le)
    · exact absurd (by linarith : |u| - 1 < x) h2
    · exact zero_le
    · exact zero_le
  calc projDensity u ≤ ∫⁻ x, ENNReal.ofReal (1 / Real.pi) * invSqrt (|u| - 1) x ∂cantorLaw :=
        lintegral_mono_ae pt
    _ = ENNReal.ofReal (1 / Real.pi) * ∫⁻ x, invSqrt (|u| - 1) x ∂cantorLaw :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal 15 := by
        gcongr; exact lintegral_invSqrt_le _
    _ = ENNReal.ofReal (15 / Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem projection_density : ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 15 / Real.pi) ∧
    EllipticLaw.projection singularLaw = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  obtain ⟨f, mf, hf, -, eq⟩ := DensityNormalization.bounded_representative projDensity
    measurable_projDensity.aemeasurable (by positivity) (ae_of_all _ projDensity_le)
  exact ⟨f, mf, hf, projection_eq.trans eq⟩

theorem norm_le_two : singularLaw {z : ℂ | 2 < ‖z‖} = 0 := by
  rw [singularLaw_apply (measurableSet_lt measurable_const continuous_norm.measurable)]
  have z : ∀ᵐ x ∂cantorLaw,
      angleLaw {θ : ℝ | ((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∈ {z : ℂ | 2 < ‖z‖}} = 0 := by
    filter_upwards [ae_unit] with x hx
    refine measure_mono_null (fun θ hθ => ?_) measure_empty
    have h : 2 < ‖((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ := hθ
    rw [norm_mul_circle hx.1] at h
    exact absurd h (by linarith [hx.2])
  rw [lintegral_congr_ae z, lintegral_zero]

theorem tail_law : LogConfinement.TailLaw (LogConfinement.tail singularLaw norm) := by
  refine ⟨1, le_rfl, 1, one_pos, fun s hs => ?_⟩
  have h2 : (2:ℝ) ≤ 2 ^ s := by
    calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hz : singularLaw {x : ℂ | (2:ℝ) ^ s < ‖x‖} = 0 :=
    measure_mono_null (fun z hz => lt_of_le_of_lt h2 hz) norm_le_two
  unfold LogConfinement.tail
  rw [measureReal_def, hz, ENNReal.toReal_zero]
  positivity

def circles : Set ℂ := {z : ℂ | ‖z‖ - 1 ∈ cantorSet}

theorem measurableSet_circles : MeasurableSet circles :=
  (by fun_prop : Measurable (fun z : ℂ => ‖z‖ - 1)) measurableSet_cantorSet

theorem singularLaw_circles_compl : singularLaw circlesᶜ = 0 := by
  rw [singularLaw_apply measurableSet_circles.compl]
  have hK : ∀ᵐ x ∂cantorLaw, x ∈ cantorSet := ae_iff.2 cantorLaw_compl
  have z : ∀ᵐ x ∂cantorLaw,
      angleLaw {θ : ℝ | ((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∈ circlesᶜ} = 0 := by
    filter_upwards [ae_unit, hK] with x hx hk
    have : {θ : ℝ | ((1 + x : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∈ circlesᶜ} = ∅ := by
      ext θ
      simp only [circles, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      rw [norm_mul_circle hx.1]; simpa using hk
    rw [this, measure_empty]
  rw [lintegral_congr_ae z, lintegral_zero]

theorem volume_circles : volume circles = 0 := by
  set N : Set ℝ := (fun r : ℝ => r - 1) ⁻¹' cantorSet with hN
  have mN : MeasurableSet N := (measurable_sub_const 1) measurableSet_cantorSet
  have h1 : volume N = 0 := by
    rw [hN, show (fun r : ℝ => r - 1) = fun r => r + -1 by funext r; ring, measure_preimage_add_right,
      volume_cantorSet]
  have e : ∫⁻ z, circles.indicator (1 : ℂ → ℝ≥0∞) z = ∫⁻ z : ℂ, N.indicator 1 ‖z‖ := by
    congr 1
  rw [← lintegral_indicator_one measurableSet_circles, e,
    HeavyTailsRadial.lintegral_norm _ (measurable_one.indicator mN)]
  have z : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), ENNReal.ofReal s * N.indicator 1 s = 0 := by
    apply ae_restrict_of_ae
    filter_upwards [compl_mem_ae_iff.2 h1] with s hs
    rw [indicator_of_notMem hs, mul_zero]
  rw [lintegral_congr_ae z, lintegral_zero, mul_zero]

theorem mutuallySingular : singularLaw ⟂ₘ volume :=
  Measure.MutuallySingular.mk singularLaw_circles_compl volume_circles fun z _ => by
    by_cases h : z ∈ circles
    · exact Or.inr h
    · exact Or.inl h

theorem no_density : ¬ ∃ d : ℂ → ℝ≥0∞, singularLaw = volume.withDensity d := by
  rintro ⟨d, hd⟩
  have h1 : singularLaw circles = 0 := by
    rw [hd]; exact withDensity_absolutelyContinuous _ _ volume_circles
  have h2 : singularLaw circles + singularLaw circlesᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_circles, measure_univ]
  rw [h1, singularLaw_circles_compl, add_zero] at h2
  exact zero_ne_one h2

open SingleSchedule Relative in

theorem singular_elliptic_reductions (M : ℂ ≃L[ℝ] ℂ) :
    ∃ F : Constants,
      (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ k C d : ℕ, ReductionAt (singularLaw.map M) (fun _ => c) F k C d) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k C d : ℕ,
        ReductionAt (singularLaw.map M) (fraction ε) F k C d) := by
  obtain ⟨f, mf, hf, pdf⟩ := projection_density
  exact EllipticHardness.elliptic_reductions M singularLaw rotationInvariant mf (fun x => (hf x).1)
    (fun x => (hf x).2) pdf tail_law

end MostLikelyDelaunay.HeavyTailsSingular
