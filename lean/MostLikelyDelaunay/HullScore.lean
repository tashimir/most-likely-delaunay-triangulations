-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.QuantilePredicates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MostLikelyDelaunay.HullScore

noncomputable def score (B c x : ℝ) := (B+x)*Real.exp (-c*x)

set_option backward.isDefEq.respectTransparency false in
private theorem corrected_deriv {B y c : ℝ} (scale : c*(B+y)=1) (x : ℝ) :
    HasDerivAt (fun s => score B c s+(s-y)^2/8)
      ((y-x)*(c*Real.exp (-c*x)-1/4)) x := by
  have ex := ((hasDerivAt_id x).const_mul (-c)).exp
  have first := (((hasDerivAt_id x).const_add B).mul ex)
  have d := (hasDerivAt_id x).sub_const y
  have second := (d.mul d).div_const 8
  have e := congrArg (fun a : ℝ => a*Real.exp (-c*x)) scale
  have deriv_eq : (1*Real.exp (-c*x)+(B+x)*(Real.exp (-c*x)*(-c*1)))+
      (1*(x-y)+(x-y)*1)/8=(y-x)*(c*Real.exp (-c*x)-1/4) := by nlinarith only [e]
  rw [←deriv_eq]
  convert first.add second using 1 <;> first | rfl | funext s; dsimp [score]; ring

private theorem coefficient {B y z : ℝ} (lo : 7/8≤B) (hi : B≤1)
    (hy : 0≤y) (hy' : y≤1/8) (hz : 0≤z) (hz' : z≤1/8) :
    1/4≤(B+y)⁻¹*Real.exp (-(B+y)⁻¹*z) := by
  have pos : 0<B+y := by linarith
  have large : 1/2≤1/(B+y) := (le_div_iff₀ pos).2 (by linarith)
  have small : 1/(B+y)≤2 := (div_le_iff₀ pos).2 (by linarith)
  have large' : (1:ℝ)/2≤(B+y)⁻¹ := large.trans_eq (one_div _ )
  have val := Real.one_sub_le_exp_neg ((B+y)⁻¹*z)
  have h0 : 1/2≤Real.exp (-(B+y)⁻¹*z) := by
    have zz := mul_le_mul_of_nonneg_right small hz
    rw [one_div] at zz
    rw [neg_mul]
    linarith only [val,zz,hz']
  have h := mul_le_mul large' h0 (by norm_num) (inv_nonneg.mpr pos.le)
  linarith only [h]

theorem peak_gap {B y x : ℝ} (lo : 7/8≤B) (hi : B≤1) (hy : 0≤y) (hy' : y≤1/8)
    (hx : 0≤x) (hx' : x≤1/8) :
    (x-y)^2/8 ≤ score B (B+y)⁻¹ y-score B (B+y)⁻¹ x := by
  let c := (B+y)⁻¹
  let H := fun z => score B c z+(z-y)^2/8
  have sc : c*(B+y)=1 := inv_mul_cancel₀ (by linarith)
  have derivH (z : ℝ) := corrected_deriv sc z
  have smooth : Differentiable ℝ H := fun z => (derivH z).differentiableAt
  have top : H x≤H y := by
    rcases le_total x y with h | h
    · apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) y) smooth.continuous.continuousOn smooth.differentiableOn
        (fun z hz => ?_) (show x∈Set.Icc 0 y from ⟨hx,h⟩) (Set.right_mem_Icc.mpr hy) h
      have hz' := interior_subset hz
      rw [(derivH z).deriv]
      exact mul_nonneg (sub_nonneg.mpr hz'.2) (sub_nonneg.mpr (coefficient lo hi hy hy' hz'.1 (hz'.2.trans hy')))
    · apply antitoneOn_of_deriv_nonpos (convex_Icc y (1/8:ℝ)) smooth.continuous.continuousOn smooth.differentiableOn
        (fun z hz => ?_) (Set.left_mem_Icc.mpr hy') (show x∈Set.Icc y (1/8) from ⟨h,hx'⟩) h
      have hz' := interior_subset hz
      rw [(derivH z).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz'.1)
        (sub_nonneg.mpr (coefficient lo hi hy hy' (hy.trans hz'.1) hz'.2))
  dsimp only [H,c] at top
  rw [sub_self,zero_pow (by decide : 2≠0),zero_div,add_zero] at top
  linarith only [top]

end MostLikelyDelaunay.HullScore
