-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.IncirclePolynomial
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.HullAntiConcentration

open IncirclePolynomial ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal

noncomputable def standardPair : Measure Point := (gaussianReal 0 1).prod (gaussianReal 0 1)

noncomputable def squareNN (x : ℝ) : ℝ≥0 := ⟨x^2,sq_nonneg x⟩

private theorem projection_law (u v : ℝ) :
    HasLaw (fun z : Point => u*z.1+v*z.2) (gaussianReal 0 (squareNN u+squareNN v)) standardPair := by
  have hX : HasLaw (Prod.fst : Point → ℝ) (gaussianReal 0 1) standardPair :=
    ⟨by fun_prop, (measurePreserving_fst (μ:=gaussianReal 0 1) (ν:=gaussianReal 0 1)).map_eq⟩
  have hY : HasLaw (Prod.snd : Point → ℝ) (gaussianReal 0 1) standardPair :=
    ⟨by fun_prop, (measurePreserving_snd (μ:=gaussianReal 0 1) (ν:=gaussianReal 0 1)).map_eq⟩
  have indep : IndepFun (fun z : Point => u*z.1) (fun z : Point => v*z.2) standardPair :=
    indepFun_prod (X:=fun x : ℝ => u*x) (Y:=fun x : ℝ => v*x) (by fun_prop) (by fun_prop)
  refine ⟨by fun_prop,?_⟩
  have e := gaussianReal_add_gaussianReal_of_indepFun indep (gaussianReal_const_mul hX u) (gaussianReal_const_mul hY v)
  simp only [mul_zero,add_zero,mul_one] at e
  exact e

theorem orientation_law (a b c : Point) (s : ℝ) :
    HasLaw (fun z : Point => orient a b (c+s • z))
      (gaussianReal (orient a b c) (squareNN (-(b.2-a.2)*s)+squareNN ((b.1-a.1)*s))) standardPair := by
  have h := gaussianReal_const_add (projection_law (-(b.2-a.2)*s) ((b.1-a.1)*s)) (orient a b c)
  rw [zero_add] at h
  convert h using 1
  ext z
  simp [orient,smul_eq_mul]
  ring

private theorem pdf_bound (u : ℝ) {v : ℝ≥0} {r : ℝ} (pos : 0<r) (var : r^2≤(v:ℝ)) (x : ℝ) :
    gaussianPDFReal u v x ≤ (2*r)⁻¹ := by
  have root : 2*r≤Real.sqrt (2*Real.pi*v) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    nlinarith [Real.two_le_pi, mul_nonneg (show 0≤Real.pi-2 by linarith [Real.two_le_pi]) (show 0≤(v:ℝ) by positivity)]
  have ex : Real.exp (-(x-u)^2/(2*v))≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ (Real.sqrt (2*Real.pi*v))⁻¹*1 :=
      mul_le_mul_of_nonneg_left ex (by positivity)
    _ ≤ _ := by rw [mul_one]; exact inv_anti₀ (by positivity) root

theorem interval_probability (u : ℝ) {v : ℝ≥0} {r δ : ℝ} (pos : 0<r) (var : r^2≤(v:ℝ)) (hd : 0≤δ) :
    (gaussianReal u v).real (Set.Icc (-δ) δ) ≤ δ/r := by
  have hv : v≠0 := by intro h; subst v; simp at var; nlinarith
  rw [Measure.real,gaussianReal_apply_eq_integral u hv,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ x))]
  calc
    _ ≤ ∫ _x in Set.Icc (-δ) δ, (2*r)⁻¹ ∂volume := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal u v).integrableOn
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      exact fun x _ => pdf_bound u pos var x
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith)]
      simp only [smul_eq_mul]
      field_simp; ring

theorem orientation_small (a b c : Point) {s b₀ : ℝ} (hs : 0<s) (hb : 0<b₀)
    (sep : (s*b₀)^2 ≤ (b.1-a.1)^2+(b.2-a.2)^2) :
    standardPair.real {z : Point | |orient a b (c+s • z)| ≤ s^2*b₀^2} ≤ b₀ := by
  have law := orientation_law a b c s
  let δ := s^2*b₀^2
  have interval := interval_probability (orient a b c)
    (v:=squareNN (-(b.2-a.2)*s)+squareNN ((b.1-a.1)*s)) (r:=s^2*b₀) (δ:=δ)
    (by positivity) (by
      change (s^2*b₀)^2 ≤ (-(b.2-a.2)*s)^2+((b.1-a.1)*s)^2
      nlinarith only [mul_le_mul_of_nonneg_right sep (sq_nonneg s)]) (by dsimp [δ]; positivity)
  have safe : {z : Point | |orient a b (c+s • z)|≤δ} =
      (fun z : Point => orient a b (c+s • z)) ⁻¹' Set.Icc (-δ) δ := by ext z; exact (abs_le (a := orient a b (c + s • z)) (b := δ))
  rw [safe,←map_measureReal_apply_of_aemeasurable law.aemeasurable measurableSet_Icc,law.map_eq]
  exact interval.trans_eq (by dsimp [δ]; field_simp)

end MostLikelyDelaunay.HullAntiConcentration
