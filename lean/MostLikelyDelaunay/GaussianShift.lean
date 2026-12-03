-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.LinePath
import MostLikelyDelaunay.GaussianFour

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MostLikelyDelaunay.GaussianShift
open LineDensity LinePath
noncomputable section

abbrev base (n : ℕ) := joint (0 : Vector n) 1

instance (n : ℕ) : IsProbabilityMeasure (base n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

def tilt {n} (d x : Vector n) : ℝ := Real.exp (scalar d x - energy d/2)
def pairTilt {n} (d x : Vector n) : ℝ := (tilt d x + tilt (-d) x)/2

private theorem tilt_meas {n} (d : Vector n) : Measurable (tilt d) := by
  unfold tilt scalar energy
  fun_prop

private theorem jointDensity_meas {n} (d : Vector n) : Measurable (density d 1) := by
  unfold density
  exact Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

private theorem prod_factor {n} (d x : Vector n) :
    density d 1 x = density (0 : Vector n) 1 x * tilt d x := by
  have a := likelihood d x 1 (Equiv.refl _)
  have b := likelihood (0 : Vector n) x 1 (Equiv.refl _)
  simp only [Function.comp_id, Equiv.coe_refl,NNReal.coe_one, div_one] at a b
  rw [a,b]
  simp only [factor, tilt,scalar,energy,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Real.exp_zero,
    pow_two, mul_one,NNReal.coe_one,add_zero]
  rw [mul_assoc, mul_assoc, ←Real.exp_add,←Real.exp_add]
  congr 2
  ring

theorem shifted_law {n} (d : Vector n) :
    joint d 1 = (base n).withDensity (fun x => ENNReal.ofReal (tilt d x)) := by
  rw [joint_density d one_ne_zero, show base n = volume.withDensity _ from joint_density 0 one_ne_zero,
    ← withDensity_mul volume (jointDensity_meas 0).ennreal_ofReal (tilt_meas d).ennreal_ofReal]
  congr 1
  funext x
  rw [prod_factor d x, ENNReal.ofReal_mul (nonnegative _ _ _)]
  rfl

private theorem exp_score {n} (d : Vector n) (c : ℝ) (x : Vector n) :
    Real.exp (c * scalar d x) = ∏ i, Real.exp ((c*d i)*x i) := by
  simp only [scalar, Finset.mul_sum, mul_assoc, Real.exp_sum]

private theorem score_int {n} (d : Vector n) (c : ℝ) :
    Integrable (fun x => Real.exp (c * scalar d x)) (base n) := by
  simp only [exp_score]
  exact Integrable.fintype_prod fun i => integrable_exp_mul_gaussianReal _

private theorem score_mean {n} (d : Vector n) (c : ℝ) :
    ∫ x, Real.exp (c * scalar d x) ∂(base n) = Real.exp (c^2 * energy d / 2) := by
  simp only [exp_score]
  change (∫ x : Fin n → ℝ, ∏ i, Real.exp (c*d i*x i) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
  rw [integral_fintype_prod_eq_prod (fun i (u : ℝ) => Real.exp ((c*d i)*u))
    (μ := fun _ => gaussianReal 0 1)]
  have each (i : Fin n) : ∫ x, Real.exp ((c*d i)*x) ∂gaussianReal 0 1 = Real.exp ((c*d i)^2/2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) (c*d i)
  simp_rw [each]
  rw [←Real.exp_sum]
  congr 1
  simp [mul_pow,energy,Finset.mul_sum,Finset.sum_div]

private theorem tilt_int {n} (d : Vector n) : Integrable (tilt d) (base n) := by
  change Integrable (fun x => Real.exp (scalar d x-energy d/2)) (base n)
  simpa only [Real.exp_sub,one_mul,div_eq_mul_inv] using (score_int d 1).mul_const (Real.exp (energy d/2))⁻¹

private theorem tilt_mean {n} (d : Vector n) : ∫ x, tilt d x ∂(base n) = 1 := by
  simp only [tilt,Real.exp_sub,integral_div]
  have h := score_mean d 1
  rw [show (∫ x, Real.exp (scalar d x) ∂(base n)) = Real.exp (energy d/2) by simpa using h,
    div_self (Real.exp_ne_zero _)]

private theorem tilt_sq {n} (d x : Vector n) :
    tilt d x ^ 2 = Real.exp (2 * scalar d x) / Real.exp (energy d) := by
  simp only [tilt,←Real.exp_nat_mul, Nat.cast_ofNat,←Real.exp_sub]
  congr 1
  ring

private theorem tilt_sq_int {n} (d : Vector n) : Integrable (fun x => tilt d x ^ 2) (base n) := by
  simpa only [tilt_sq,div_eq_mul_inv] using (score_int d 2).mul_const (Real.exp (energy d))⁻¹

private theorem tilt_sq_mean {n} (d : Vector n) : ∫ x, tilt d x ^ 2 ∂(base n) = Real.exp (energy d) := by
  simp only [tilt_sq,integral_div,score_mean]
  rw [←Real.exp_sub]
  congr 1
  ring

private theorem energy_neg {n} (d : Vector n) : energy (-d) = energy d := by simp [energy]

private theorem cross {n} (d x : Vector n) : tilt d x * tilt (-d) x = Real.exp (-energy d) := by
  rw [tilt,tilt,←Real.exp_add,energy_neg]
  congr 1; simp only [scalar,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib];ring

theorem mixed_moments {n} (d : Vector n) :
    Integrable (pairTilt d) (base n) ∧ (∫ x, pairTilt d x ∂(base n)) = 1 ∧
    Integrable (fun x => pairTilt d x ^ 2) (base n) ∧
    (∫ x, pairTilt d x ^ 2 ∂(base n)) = Real.cosh (energy d) := by
  have pi := ((tilt_int d).add (tilt_int (-d))).div_const 2
  refine ⟨pi, ?_, ?_, ?_⟩
  · simp only [pairTilt,integral_div,integral_add (tilt_int d) (tilt_int (-d)),tilt_mean]; norm_num
  all_goals
    have value (x : Vector n) : pairTilt d x ^ 2 =
        (tilt d x^2 + tilt (-d) x^2 + 2*Real.exp (-energy d))/4 := by
      unfold pairTilt
      rw [←cross d x]
      ring
    simp only [value]
  · exact (((tilt_sq_int d).add (tilt_sq_int (-d))).add (integrable_const _)).div_const _
  · have sumInt : Integrable (fun x => tilt d x ^ 2 + tilt (-d) x ^ 2) (base n) :=
      (tilt_sq_int d).add (tilt_sq_int (-d))
    rw [integral_div, integral_add sumInt (integrable_const _),
      integral_add (tilt_sq_int d) (tilt_sq_int (-d)), tilt_sq_mean, tilt_sq_mean, integral_const]
    simp [measureReal_def,energy_neg,Real.cosh_eq]
    ring

private theorem set_probability {n} (d : Vector n) {s : Set (Vector n)} (hs : MeasurableSet s) :
    (joint d 1).real s = ∫ x in s, tilt d x ∂(base n) := by
  rw [shifted_law, measureReal_def, withDensity_apply _ hs,
    ←ofReal_integral_eq_lintegral_ofReal (tilt_int d).restrict
      (ae_of_all _ (fun x => (Real.exp_pos _).le))]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x => (Real.exp_pos _).le)

private theorem reflected {n} (d : Vector n) {s : Set (Vector n)} (hs : MeasurableSet s)
    (even : (fun x : Vector n => -x) ⁻¹' s = s) : (joint (-d) 1).real s = (joint d 1).real s := by
  have map := Measure.pi_map_pi (μ := fun i => gaussianReal (d i) 1)
    (f := fun _ (x : ℝ) => -x) (fun _ => measurable_neg.aemeasurable)
  simp_rw [gaussianReal_map_neg] at map
  change (Measure.pi (fun i => gaussianReal (-(d i)) 1)).real s=_
  rw [←map,measureReal_def,Measure.map_apply (by fun_prop) hs]
  change (Measure.pi (fun i => gaussianReal (d i) 1) ((fun x : Vector n => -x) ⁻¹' s)).toReal = _
  rw [even]; rfl

private theorem zero_mean_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (fi : Integrable f μ) (mean : ∫ x, f x ∂μ = 0)
    (sqI : Integrable (fun x => f x ^ 2) μ) {s : Set Ω} (hs : MeasurableSet s) :
    |∫ x in s, f x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) / 2 := by
  have comp := integral_add_compl hs fi
  rw [mean] at comp
  have equal : |∫ x in sᶜ, f x ∂μ| = |∫ x in s, f x ∂μ| := by
    rw [show (∫ x in sᶜ, f x ∂μ) = -(∫ x in s, f x ∂μ) by linarith only [comp], abs_neg]
  have a := abs_integral_le_integral_abs (f := f) (μ := μ.restrict s)
  have b := abs_integral_le_integral_abs (f := f) (μ := μ.restrict sᶜ)
  rw [equal] at b
  have c := integral_add_compl hs fi.abs
  let m := ∫ x, |f x| ∂μ
  have mean_sq : m ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
    have pos : 0 ≤ ∫ x, f x ^ 2 - (2*m) * |f x| + m^2 ∂μ := by
      apply integral_nonneg
      intro x
      change 0 ≤ f x ^ 2 - (2*m)*|f x| + m^2
      nlinarith [sq_nonneg (|f x|-m),sq_abs (f x)]
    have mix : Integrable (fun x => f x ^ 2 - (2*m)*|f x|) μ := sqI.sub (fi.abs.const_mul _)
    rw [integral_add mix (integrable_const _), integral_sub sqI (fi.abs.const_mul _),
      integral_const_mul, integral_const] at pos
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at pos
    change 0 ≤ (∫ x, f x^2 ∂μ) - (2*m)*m + m^2 at pos
    linarith only [pos]
  have endcap := Real.le_sqrt_of_sq_le mean_sq
  change (∫ x, |f x| ∂μ) ≤ _ at endcap
  linarith only [a,b,c,endcap]

theorem even_event {n} (d : Vector n) {s : Set (Vector n)} (hs : MeasurableSet s)
    (even : (fun x : Vector n => -x) ⁻¹' s = s) :
    |(joint d 1).real s - (base n).real s| ≤ Real.sqrt (Real.cosh (energy d) - 1) / 2 := by
  obtain ⟨pi,mean,sqi,sqmean⟩ := mixed_moments d
  let f := fun x => pairTilt d x - 1
  have fi : Integrable f (base n) := pi.sub (integrable_const _)
  have fmean : ∫ x, f x ∂(base n) = 0 := by
    simp [f, integral_sub pi (integrable_const _),mean,measureReal_def]
  have formula (x : Vector n) : f x ^ 2 = pairTilt d x ^ 2 - 2*pairTilt d x + 1 := by dsimp [f];ring
  have mid : Integrable (fun x => pairTilt d x ^ 2 - 2*pairTilt d x) (base n) :=
    sqi.sub (pi.const_mul _)
  have f2 : Integrable (fun x => f x ^ 2) (base n) := by
    simp only [formula]
    exact mid.add (integrable_const _)
  have fm : ∫ x, f x ^ 2 ∂(base n) = Real.cosh (energy d)-1 := by
    simp only [formula,integral_add mid (integrable_const _),integral_sub sqi (pi.const_mul _),
      integral_const_mul,mean,sqmean,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    ring
  have ev : ∫ x in s, pairTilt d x ∂(base n) = (joint d 1).real s := by
    simp only [pairTilt,integral_div,integral_add (tilt_int d).restrict (tilt_int (-d)).restrict,
      ←set_probability _ hs,reflected d hs even]
    ring
  have bound := zero_mean_event fi fmean f2 hs
  simpa [f,integral_sub pi.restrict (integrable_const _),setIntegral_const,ev,fm,smul_eq_mul] using bound
end
end MostLikelyDelaunay.GaussianShift
