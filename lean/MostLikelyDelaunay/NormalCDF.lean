-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.LineDensity
import MostLikelyDelaunay.Truncation
import MostLikelyDelaunay.Parity
import Mathlib.Analysis.Complex.ExponentialBounds

namespace MostLikelyDelaunay.NormalCDF
open MeasureTheory ProbabilityTheory Set
noncomputable section

def phi := LocalMeans.cdf (gaussianReal 0 1)
def alpha : ℝ := (Real.sqrt (2*Real.pi))⁻¹
def area (r : ℝ) := ∫ x in (0:ℝ)..r, Real.exp (-(x^2)/2)

theorem alpha_range : 0<alpha ∧ alpha≤1 := by
  have h : (1:ℝ)≤Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi]
  exact ⟨by unfold alpha;positivity,inv_le_one_of_one_le₀ h⟩

theorem density (x : ℝ) : gaussianPDFReal 0 1 x=alpha*Real.exp (-(x^2)/2) := by
  simp [gaussianPDFReal,alpha]

theorem lipschitz (x y : ℝ) : |phi x-phi y|≤|x-y| := by
  have h:=Truncation.cdf_lipschitz_of_density (gaussianReal 0 1) (G:=1) (by norm_num)
    (gaussianPDF 0 1) (gaussianReal_of_var_ne_zero _ one_ne_zero) (ae_of_all _ (fun a=>?_)) x y
  · simpa [phi] using h
  apply ENNReal.ofReal_le_ofReal
  rw [density]
  have small : Real.exp (-(a^2)/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg a])
  exact (mul_le_mul_of_nonneg_left small alpha_range.1.le).trans (by simpa using alpha_range.2)

theorem symmetry (r : ℝ) : phi (-r)=1-phi r := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply Parity.cdf_neg (gaussianReal 0 1) _ r
  exact ⟨measurable_neg,by simpa using (gaussianReal_map_neg (μ:=0) (v:=1))⟩

theorem at_zero : phi 0=1/2 := by
  have h:=symmetry 0
  rw [neg_zero] at h
  linarith

private theorem increment {l u : ℝ} (leq : l≤u) :
    phi u - phi l = ∫ x in l..u, gaussianPDFReal 0 1 x := by
  have h:=measureReal_sdiff (μ:=gaussianReal 0 1) (Iic_subset_Iic.mpr leq) measurableSet_Iic
  have eq : Iic u \ Iic l=Ioc l u := by ext x;simp [and_comm]
  rw [eq] at h
  change (gaussianReal 0 1).real (Iic u) - (gaussianReal 0 1).real (Iic l) = _
  rw [←h,intervalIntegral.integral_of_le leq,measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x=>gaussianPDFReal_nonneg _ _ x)

theorem integral_formula (x : ℝ) : phi x=1/2+alpha*area x := by
  have h : phi x-phi 0=∫ t in (0:ℝ)..x,gaussianPDFReal 0 1 t := by
    rcases le_total 0 x with hx|hx
    · exact increment hx
    · rw [intervalIntegral.integral_symm,←increment hx];ring
  simp_rw [density,intervalIntegral.integral_const_mul] at h
  change phi x-phi 0=alpha*area x at h
  rw [at_zero] at h
  linarith

theorem left_tail (K : ℝ) (hK : 0≤K) : phi (-K)≤Real.exp (-(K^2)/2) := by
  have h:=measure_le_le_exp_mul_mgf (X:=id) (μ:=gaussianReal 0 1) (-K) (neg_nonpos.mpr hK)
    (integrable_exp_mul_gaussianReal (-K))
  rw [mgf_id_gaussianReal,←Real.exp_add] at h
  change (gaussianReal 0 1).real {ω : ℝ | ω≤ -K}≤_
  exact h.trans_eq (congrArg Real.exp (by push_cast;ring))

theorem bracket (b : ℕ) (hb : 0<b) :
    phi (-(b+2:ℝ))≤1/(8*(2:ℝ)^b) ∧ 1-1/(8*(2:ℝ)^b)≤phi (b+2:ℝ) := by
  have h := left_tail ((b:ℝ)+2) (by positivity)
  have bh : (1:ℝ)≤b := by exact_mod_cast hb
  have decay : Real.exp (-(((b:ℝ)+2)^2)/2)≤Real.exp (-(b+3:ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((b:ℝ)-1)])
  have two : (2:ℝ)^(b+3) ≤ Real.exp ((b+3:ℕ):ℝ) := by
    rw [show ((b+3:ℕ):ℝ)=(b+3:ℕ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
  have last : Real.exp (-(b+3:ℝ)) ≤ 1/(8*(2:ℝ)^b) := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    convert two using 1 <;> push_cast <;> ring
  have a:=h.trans (decay.trans last)
  exact ⟨a,by rw [symmetry] at a;linarith⟩

end
end MostLikelyDelaunay.NormalCDF
