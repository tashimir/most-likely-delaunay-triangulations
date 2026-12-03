-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.GaussianShift
import MostLikelyDelaunay.HullAntiConcentration

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MostLikelyDelaunay.HullRoundShift
open LineDensity LinePath GaussianShift IncirclePolynomial HullAntiConcentration

noncomputable section

private theorem tilt_meas {n} (d : Vector n) : Measurable (tilt d) := by
  unfold tilt scalar energy
  fun_prop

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

private theorem tilt_sq_mean {n} (d : Vector n) :
    ∫ x, tilt d x ^ 2 ∂(base n) = Real.exp (energy d) := by
  simp only [tilt_sq,integral_div,score_mean]
  rw [←Real.exp_sub]
  congr 1
  ring

private theorem abs_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (fi : Integrable f μ) (sqI : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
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
  exact Real.le_sqrt_of_sq_le mean_sq

theorem function_shift {n} (d : Vector n) {g : Vector n → ℝ} (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    |∫ x, g x ∂(joint d 1) - ∫ x, g x ∂(base n)| ≤ Real.sqrt (Real.exp (energy d) - 1) / 2 := by
  have dens : ∫ x, g x ∂(joint d 1) = ∫ x, tilt d x * g x ∂(base n) := by
    rw [shifted_law, integral_withDensity_eq_integral_toReal_smul (tilt_meas d).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext x
    rw [ENNReal.toReal_ofReal (show 0 ≤ tilt d x from (Real.exp_pos _).le), smul_eq_mul]
  let f := fun x => tilt d x - 1
  have fi : Integrable f (base n) := (tilt_int d).sub (integrable_const 1)
  have fmean : ∫ x, f x ∂(base n) = 0 := by
    simp only [f, integral_sub (tilt_int d) (integrable_const _), tilt_mean, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have gb (x : Vector n) : |g x - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [h0 x], by linarith [h1 x]⟩
  have gi : Integrable g (base n) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have tg : Integrable (fun x => tilt d x * g x) (base n) := by
    have h := (tilt_int d).bdd_mul (c := 1) hg.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
    simpa only [mul_comm] using h
  have hgf : Integrable (fun x => (g x - 1/2) * f x) (base n) :=
    fi.bdd_mul (c := 1/2) (hg.sub_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact gb x)
  have key : ∫ x, tilt d x * g x ∂(base n) - ∫ x, g x ∂(base n) =
      ∫ x, (g x - 1/2) * f x ∂(base n) := by
    have e1 : (fun x => (g x - 1/2) * f x) = fun x => (tilt d x * g x - g x) - (1/2) * f x := by
      funext x; simp only [f]; ring
    have tgg : Integrable (fun x => tilt d x * g x - g x) (base n) := tg.sub gi
    have hf : Integrable (fun x => (1/2:ℝ) * f x) (base n) := fi.const_mul _
    rw [e1, integral_sub tgg hf, integral_sub tg gi, integral_const_mul, fmean, mul_zero, sub_zero]
  have bound : |∫ x, (g x - 1/2) * f x ∂(base n)| ≤ (1/2) * ∫ x, |f x| ∂(base n) := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono hgf.abs (fi.abs.const_mul _) fun x => ?_
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (gb x) (abs_nonneg _)
  have formula (x : Vector n) : f x ^ 2 = tilt d x ^ 2 - 2 * tilt d x + 1 := by
    simp only [f]; ring
  have mid : Integrable (fun x => tilt d x ^ 2 - 2 * tilt d x) (base n) :=
    (tilt_sq_int d).sub ((tilt_int d).const_mul _)
  have f2 : Integrable (fun x => f x ^ 2) (base n) := by
    simp only [formula]; exact mid.add (integrable_const _)
  have fm : ∫ x, f x ^ 2 ∂(base n) = Real.exp (energy d) - 1 := by
    simp only [formula, integral_add mid (integrable_const _),
      integral_sub (tilt_sq_int d) ((tilt_int d).const_mul _), integral_const_mul, tilt_mean,
      tilt_sq_mean, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have l1 := abs_mean_le fi f2
  rw [fm] at l1
  rw [dens, key]
  linarith [bound, l1]

theorem event_shift {n} (d : Vector n) {s : Set (Vector n)} (hs : MeasurableSet s) :
    |(joint d 1).real s - (base n).real s| ≤ Real.sqrt (Real.exp (energy d) - 1) / 2 := by
  have h := function_shift d (g := s.indicator 1) (measurable_one.indicator hs)
    (fun x => by by_cases hx : x ∈ s <;> simp [hx]) (fun x => by by_cases hx : x ∈ s <;> simp [hx])
  rwa [integral_indicator_one hs, integral_indicator_one hs] at h

def cost (v : Point) : ℝ := Real.sqrt (Real.exp (v.1^2+v.2^2) - 1) / 2

theorem cost_nonneg (v : Point) : 0 ≤ cost v := by
  unfold cost; positivity

theorem cost_le {v : Point} {r : ℝ} (hr : 0 ≤ r) (r1 : r ≤ 1) (hv : v.1^2+v.2^2 ≤ r^2) :
    cost v ≤ r := by
  have t0 : 0 ≤ v.1^2+v.2^2 := by positivity
  have t1 : v.1^2+v.2^2 ≤ 1 := hv.trans (by nlinarith)
  have e := Real.abs_exp_sub_one_sub_id_le (x := v.1^2+v.2^2) (by rw [abs_of_nonneg t0]; exact t1)
  have up : Real.exp (v.1^2+v.2^2) - 1 ≤ (2*r)^2 := by
    have := (abs_le.mp e).2
    nlinarith [mul_nonneg t0 (sub_nonneg.mpr t1)]
  have root := Real.sqrt_le_sqrt up
  rw [Real.sqrt_sq (by linarith)] at root
  unfold cost
  linarith

private theorem shift_law {n} (d : Vector n) :
    MeasurePreserving (fun x : Vector n => x + d) (base n) (joint d 1) := by
  refine ⟨by fun_prop, ?_⟩
  have map := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun i (x : ℝ) => x + d i) (fun _ => (measurable_add_const _).aemeasurable)
  simp_rw [gaussianReal_map_add_const, zero_add] at map
  exact map

private theorem pair_law :
    MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ Point) (base 2) standardPair :=
  measurePreserving_finTwoArrow (gaussianReal 0 1)

theorem plane_function_shift (v : Point) {g : Point → ℝ} (hg : Measurable g)
    (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) :
    |∫ z, g (z + v) ∂standardPair - ∫ z, g z ∂standardPair| ≤ cost v := by
  let d : Vector 2 := ![v.1, v.2]
  have he (x : Vector 2) :
      (MeasurableEquiv.finTwoArrow x : Point) + v = MeasurableEquiv.finTwoArrow (x + d) := by
    apply Prod.ext <;> simp [d, MeasurableEquiv.finTwoArrow, Matrix.vecHead, Matrix.vecTail]
  have gm : Measurable fun x : Vector 2 => g (MeasurableEquiv.finTwoArrow x) :=
    hg.comp MeasurableEquiv.finTwoArrow.measurable
  have I0 : ∫ z, g z ∂standardPair = ∫ x, g (MeasurableEquiv.finTwoArrow x) ∂(base 2) :=
    (pair_law.integral_comp' g).symm
  have I1 : ∫ z, g (z + v) ∂standardPair = ∫ y, g (MeasurableEquiv.finTwoArrow y) ∂(joint d 1) := by
    calc ∫ z, g (z + v) ∂standardPair
        = ∫ x, g ((MeasurableEquiv.finTwoArrow x : Point) + v) ∂(base 2) :=
          (pair_law.integral_comp' (fun z => g (z + v))).symm
      _ = ∫ x, g (MeasurableEquiv.finTwoArrow (x + d)) ∂(base 2) := by simp only [he]
      _ = ∫ y, g (MeasurableEquiv.finTwoArrow y) ∂(joint d 1) := by
          rw [← (shift_law d).map_eq, integral_map (shift_law d).measurable.aemeasurable
            gm.aestronglyMeasurable]
  have en : energy d = v.1^2+v.2^2 := by simp [energy, d, Fin.sum_univ_two]
  rw [I0, I1, cost, ← en]
  exact function_shift d gm (fun _ => h0 _) (fun _ => h1 _)

theorem plane_event_shift (v : Point) {A : Set Point} (hA : MeasurableSet A) :
    |standardPair.real ((fun z => z + v) ⁻¹' A) - standardPair.real A| ≤ cost v := by
  have h := plane_function_shift v (g := A.indicator 1) (measurable_one.indicator hA)
    (fun z => by by_cases hz : z ∈ A <;> simp [hz]) (fun z => by by_cases hz : z ∈ A <;> simp [hz])
  have pre : MeasurableSet ((fun z => z + v) ⁻¹' A) := (measurable_add_const v) hA
  have e1 : ∫ z, A.indicator 1 (z + v) ∂standardPair = standardPair.real ((fun z => z + v) ⁻¹' A) := by
    rw [← integral_indicator_one pre]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z + v ∈ A <;> simp [hz]
  rwa [e1, integral_indicator_one hA] at h

theorem plane_event_shift_le (v : Point) {A : Set Point} (hA : MeasurableSet A) {r : ℝ}
    (hr : 0 ≤ r) (r1 : r ≤ 1) (hv : v.1^2+v.2^2 ≤ r^2) :
    |standardPair.real ((fun z => z + v) ⁻¹' A) - standardPair.real A| ≤ r :=
  (plane_event_shift v hA).trans (cost_le hr r1 hv)

end
end MostLikelyDelaunay.HullRoundShift
