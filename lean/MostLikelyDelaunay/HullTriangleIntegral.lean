-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTriangleMap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace MostLikelyDelaunay.HullTriangleIntegral
open Set MeasureTheory IncirclePolynomial HullTriangleMap
open ContinuousLinearMap

noncomputable def derivative (a b c : Point) (x : Point) : Point →L[ℝ] Point :=
  (fst ℝ ℝ ℝ).smulRight (c-a) +
  ((1-x.1) • snd ℝ ℝ ℝ+x.2 • (-(fst ℝ ℝ ℝ))).smulRight (b-a)

private theorem deriv_at (a b c : Point) (x : Point) :
    HasFDerivAt (atPoint a b c) (derivative a b c x) x := by
  have f := hasFDerivAt_fst (𝕜:=ℝ) (p:=x)
  have s := hasFDerivAt_snd (𝕜:=ℝ) (p:=x)
  have op := (((hasFDerivAt_const (1:ℝ) x).sub f).mul s).smul_const (b-a)
  unfold atPoint derivative
  simpa only [zero_sub,zero_add,Pi.add_def,Pi.sub_apply,Pi.mul_apply] using
    (((hasFDerivAt_const a x).add (f.smul_const (c-a))).add op)

theorem jacobian (a b c : Point) (x : Point) : (derivative a b c x).det= -(1-x.1)*orient a b c := by
  change LinearMap.det ((derivative a b c x):Point→ₗ[ℝ]Point)=_
  rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,derivative,orient,smul_eq_mul]
  ring

theorem integral (a b c : Point) (nonzero : orient a b c≠0) (g : Point→ℝ) :
    (∫ z in convexHull ℝ ({a,b,c}:Set Point),g z) =
    ∫ x in square,((1-x.1)*|orient a b c|)*g (atPoint a b c x) := by
  rw [←HullTriangleMap.image]
  let : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h:=integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Point)
    HullTriangleMap.measurable (fun x _=>(deriv_at a b c x).hasFDerivWithinAt)
    (injective nonzero) g
  rw [h,Measure.restrict_congr_set full]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro x hx
  change |(derivative a b c x).det| • _ = _
  rw [jacobian,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hx.1.2),smul_eq_mul]

end MostLikelyDelaunay.HullTriangleIntegral
