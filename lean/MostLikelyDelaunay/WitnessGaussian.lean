-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.PlanarGaussian
import MostLikelyDelaunay.EllipticRandomized
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MostLikelyDelaunay.WitnessGaussian
open MeasureTheory ProbabilityTheory EllipticLaw SingleSchedule Relative
open ClassesNative MachineModel OneCallDecision

noncomputable section

def unitRotation (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  map_add' x y := mul_add u x y
  map_smul' r z := by
    simp only [RingHom.id_apply, Complex.real_smul]
    ring
  left_inv z := by
    have h0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    simp [← mul_assoc, inv_mul_cancel₀ h0]
  right_inv z := by
    have h0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    simp [← mul_assoc, mul_inv_cancel₀ h0]
  norm_map' z := by
    change ‖u * z‖ = ‖z‖
    rw [norm_mul, hu, one_mul]

theorem rotationInvariant_of_radial (ν : Measure ℂ) {f : ℂ → ℝ} (hm : Measurable f)
    (radial : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (density : ν = volume.withDensity (fun z => ENNReal.ofReal (f z))) : RotationInvariant ν := by
  intro u hu
  have T : MeasurePreserving (fun z : ℂ => u * z) volume volume := (unitRotation u hu).measurePreserving
  refine ⟨T.measurable, ?_⟩
  rw [density]
  ext s hs
  rw [Measure.map_apply T.measurable hs, withDensity_apply _ hs, withDensity_apply _ (T.measurable hs)]
  calc ∫⁻ z in (fun z => u * z) ⁻¹' s, ENNReal.ofReal (f z)
      = ∫⁻ z in (fun z => u * z) ⁻¹' s, ENNReal.ofReal (f (u * z)) := by
        congr 1
        funext z
        rw [radial z (u * z) (by rw [norm_mul, hu, one_mul])]
    _ = ∫⁻ z in s, ENNReal.ofReal (f z) := T.setLIntegral_comp_preimage hs hm.ennreal_ofReal

theorem rotationInvariant : RotationInvariant PlanarGaussian.law :=
  rotationInvariant_of_radial _ PlanarGaussian.measurable_density PlanarGaussian.radial
    PlanarGaussian.law_eq_withDensity

theorem projection_eq : projection PlanarGaussian.law =
    volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
  have re : (fun z : ℂ => inner ℝ (1:ℂ) z) = Complex.re := by
    funext z
    change (z * star (1:ℂ)).re = z.re
    simp
  have fst : Complex.re ∘ Complex.measurableEquivRealProd.symm = Prod.fst := by
    funext p
    rfl
  unfold projection
  rw [re]
  change (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    Complex.measurableEquivRealProd.symm).map Complex.re = _
  rw [Measure.map_map Complex.measurable_re Complex.measurableEquivRealProd.symm.measurable, fst,
    Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rfl

theorem projection_density_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [NormalCDF.density]
  have h := NormalCDF.alpha_range
  have e : Real.exp (-(x^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  calc NormalCDF.alpha * Real.exp (-(x^2)/2) ≤ 1 * 1 :=
        mul_le_mul h.2 e (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

structure EllipticHypotheses (ν : Measure ℂ) : Prop where
  probability : IsProbabilityMeasure ν
  rotation : RotationInvariant ν
  projection_density : ∃ (f : ℝ → ℝ) (G : ℝ), Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ G) ∧
    projection ν = volume.withDensity (fun x => ENNReal.ofReal (f x))
  tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)

structure RadialHypotheses (ν : Measure ℂ) : Prop where
  probability : IsProbabilityMeasure ν
  density : ∃ (f : ℂ → ℝ) (K : ℝ), Measurable f ∧ (∀ z, 0 ≤ f z) ∧ (∀ z, f z ≤ K) ∧
    (∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w) ∧ ν = volume.withDensity (fun z => ENNReal.ofReal (f z))
  tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)

theorem gaussian_radial : RadialHypotheses PlanarGaussian.law :=
  ⟨inferInstance, ⟨_, _, PlanarGaussian.measurable_density, PlanarGaussian.density_nonneg,
    PlanarGaussian.density_bound, PlanarGaussian.radial, PlanarGaussian.law_eq_withDensity⟩,
    PlanarGaussian.tail⟩

theorem gaussian_elliptic : EllipticHypotheses PlanarGaussian.law :=
  ⟨inferInstance, rotationInvariant, ⟨_, 1, measurable_gaussianPDFReal 0 1, gaussianPDFReal_nonneg 0 1,
    projection_density_le, projection_eq⟩, PlanarGaussian.tail⟩

theorem elliptic_reductions_of_hypotheses {ν : Measure ℂ} (h : EllipticHypotheses ν) (M : ℂ ≃L[ℝ] ℂ) :
    ∃ F : Constants,
      (∀ c : ℝ, 0<c → c≤1 → ∃ k C d : ℕ, ReductionAt (ν.map M) (fun _=>c) F k C d) ∧
      (∀ ε : ℝ, 0<ε → ε<1 → ∃ k C d : ℕ, ReductionAt (ν.map M) (fraction ε) F k C d) := by
  have := h.probability
  obtain ⟨f, G, mf, nonneg, cap, pdf⟩ := h.projection_density
  exact EllipticHardness.elliptic_reductions M ν h.rotation mf nonneg cap pdf h.tail

theorem gaussian_elliptic_reductions (M : ℂ ≃L[ℝ] ℂ) :
    ∃ F : Constants,
      (∀ c : ℝ, 0<c → c≤1 →
        ∃ k C d : ℕ, ReductionAt (PlanarGaussian.law.map M) (fun _=>c) F k C d) ∧
      (∀ ε : ℝ, 0<ε → ε<1 →
        ∃ k C d : ℕ, ReductionAt (PlanarGaussian.law.map M) (fraction ε) F k C d) :=
  elliptic_reductions_of_hypotheses gaussian_elliptic M

theorem randomized_of_hypotheses {ν : Measure ℂ} (h : EllipticHypotheses ν) (M : ℂ ≃L[ℝ] ℂ)
    (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,RandomizedGuarantee.Guarantee (ν.map M) (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,RandomizedGuarantee.Guarantee (ν.map M) (fraction ε) p → NativeNP=NativeRP) := by
  have := h.probability
  obtain ⟨f, G, mf, nonneg, cap, pdf⟩ := h.projection_density
  exact EllipticRandomized.randomized M ν h.rotation mf nonneg cap pdf h.tail hard

theorem gaussian_randomized (M : ℂ ≃L[ℝ] ℂ) (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,
      RandomizedGuarantee.Guarantee (PlanarGaussian.law.map M) (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,
      RandomizedGuarantee.Guarantee (PlanarGaussian.law.map M) (fraction ε) p → NativeNP=NativeRP) :=
  randomized_of_hypotheses gaussian_elliptic M hard

theorem map_refl : PlanarGaussian.law.map (ContinuousLinearEquiv.refl ℝ ℂ) = PlanarGaussian.law :=
  Measure.map_id

theorem constant_factor_of_hypotheses {ν : Measure ℂ} (h : RadialHypotheses ν) {c : ℝ} (hc : 0<c)
    (lc : c≤1) : ∃ (F : Constants) (k C d : ℕ), ReductionAt ν (fun _=>c) F k C d := by
  have := h.probability
  obtain ⟨f, K, hm, pos, upper, radial, density⟩ := h.density
  exact Relative.constant_factor ν hm pos upper radial density h.tail hc lc

theorem decaying_factor_of_hypotheses {ν : Measure ℂ} (h : RadialHypotheses ν) {ε : ℝ} (hε : 0<ε)
    (lε : ε<1) : ∃ (F : Constants) (k C d : ℕ), ReductionAt ν (fraction ε) F k C d := by
  have := h.probability
  obtain ⟨f, K, hm, pos, upper, radial, density⟩ := h.density
  exact Relative.decaying_factor ν hm pos upper radial density h.tail hε lε

theorem np_eq_rp_of_hypotheses {ν : Measure ℂ} (h : RadialHypotheses ν) (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,RandomizedGuarantee.Guarantee ν (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,RandomizedGuarantee.Guarantee ν (fraction ε) p → NativeNP=NativeRP) := by
  have := h.probability
  obtain ⟨f, K, hm, pos, upper, radial, density⟩ := h.density
  exact ⟨fun c hc lc p approx => RandomizedCollapse.constant_np_eq_rp ν hm pos upper radial density h.tail
      hc lc p approx hard,
    fun ε hε lε p approx => RandomizedCollapse.decaying_np_eq_rp ν hm pos upper radial density h.tail
      hε lε p approx hard⟩

theorem gaussian_factor :
    (∀ c : ℝ, 0<c → c≤1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt PlanarGaussian.law (fun _=>c) F k C d) ∧
    (∀ ε : ℝ, 0<ε → ε<1 → ∃ (F : Constants) (k C d : ℕ),
      ReductionAt PlanarGaussian.law (fraction ε) F k C d) :=
  ⟨fun _ hc lc => constant_factor_of_hypotheses gaussian_radial hc lc,
    fun _ hε lε => decaying_factor_of_hypotheses gaussian_radial hε lε⟩

theorem gaussian_np_eq_rp (hard : NativeHard basis yes) :
    (∀ c : ℝ,0<c → c≤1 → ∀ p,
      RandomizedGuarantee.Guarantee PlanarGaussian.law (fun _=>c) p → NativeNP=NativeRP) ∧
    (∀ ε : ℝ,0<ε → ε<1 → ∀ p,
      RandomizedGuarantee.Guarantee PlanarGaussian.law (fraction ε) p → NativeNP=NativeRP) :=
  np_eq_rp_of_hypotheses gaussian_radial hard

end

end MostLikelyDelaunay.WitnessGaussian
