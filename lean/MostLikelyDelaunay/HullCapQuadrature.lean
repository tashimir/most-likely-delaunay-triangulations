-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCapMass
import MostLikelyDelaunay.HullRectangle
import MostLikelyDelaunay.HullCubeAssembly

namespace MostLikelyDelaunay.HullCapQuadrature
open Set MeasureTheory IncirclePolynomial HullTriangleMap HullRectangle
open HullCapMass HullCubeAssembly HullAntiConcentration
open HullCapIntegral HullCubature NormalCDF TaylorBounds

private theorem coordinates (F : Frame) (R : ℕ) (x y : Point) :
    atPoint (left F) (right F) (tip F ((R:ℝ)*x.1) (R*(2*x.2-1))) y =
    (loc F.offset.1 F.tangent.1 F.normal.1 F.length F.scale R (pack x y),
     loc F.offset.2 F.tangent.2 F.normal.2 F.length F.scale R (pack x y)) := by
  apply Prod.ext <;> simp [atPoint,left,right,tip,loc,height,lateral,pack,smul_eq_mul] <;> ring

private theorem evaluation (F : Frame) (R : ℕ) (x y : Point) :
    2*(R:ℝ)^2*HullCapMass.pdf (HullRectangle.change R F.shift x)*
      (((1-y.1)*(F.length*F.scale*(R*x.1)))*
       HullCapMass.pdf (atPoint (left F) (right F) (tip F (R*x.1) (R*(2*x.2-1))) y))=
    prefactor F R (alpha^4) (pack x y)*Real.exp (-exponent F R (pack x y)) := by
  rw [coordinates]
  unfold HullCapMass.pdf exponent prefactor
  rw [show -(((height R (pack x y)-F.shift)^2+(lateral R (pack x y))^2+
      (loc F.offset.1 F.tangent.1 F.normal.1 F.length F.scale R (pack x y))^2+
      (loc F.offset.2 F.tangent.2 F.normal.2 F.length F.scale R (pack x y))^2)/2)=
      -((height R (pack x y)-F.shift)^2+(lateral R (pack x y))^2)/2+
      -((loc F.offset.1 F.tangent.1 F.normal.1 F.length F.scale R (pack x y))^2+
       (loc F.offset.2 F.tangent.2 F.normal.2 F.length F.scale R (pack x y))^2)/2 by ring,Real.exp_add]
  simp [HullRectangle.change,height,lateral,pack]
  ring

theorem truncated_integral (F : Frame) {R : ℕ} (radius : 0<R)
    (length : 0<F.length) (scale : 0<F.scale)
    (frame : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) :
    (∫ z in region R F.shift,standardPair.real (triangle F (z.1+F.shift) z.2) ∂standardPair)=
    ∫ z,prefactor F R (alpha^4) z*Real.exp (-exponent F R z) ∂box := by
  have rad : 0<(R:ℝ) := by exact_mod_cast radius
  rw [density_integral,substitution rad,iterated]
  · have good : ∀ᵐ x ∂(volume.restrict square),0<x.1 := by
      have neq : ∀ᵐ x ∂(volume : Measure Point),x.1≠0 :=
        (Measure.quasiMeasurePreserving_fst (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))).ae (volume.ae_ne 0)
      filter_upwards [ae_restrict_of_ae neq,ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx h
      exact lt_of_le_of_ne h.1.1 hx.symm
    apply integral_congr_ae
    filter_upwards [good] with x hx
    have eq : (HullRectangle.change R F.shift x).1+F.shift=(R:ℝ)*x.1 := by
      dsimp [HullRectangle.change]; ring
    simp only [eq,mass F _ length scale (mul_pos rad hx) frame]
    rw [←mul_assoc,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (evaluation F R x)
  · unfold prefactor exponent loc height lateral
    fun_prop

theorem polynomial_error (F : Frame) {U R : ℕ} (b : Bounds F U) (radius : 0<R)
    (length : 0<F.length) (scale : 0<F.scale)
    (frame : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) (q : ℕ) :
    |(∫ z in region R F.shift,standardPair.real (triangle F (z.1+F.shift) z.2) ∂standardPair)-
      ∫ x,prefactor F R (alpha^4) x*partialExp (degree (budget U R q)) (-exponent F R x) ∂box|
      ≤1/(2:ℝ)^q := by
  rw [truncated_integral F radius length scale frame]
  exact truncated_cap_error F b R q _ (by
    rw [abs_of_nonneg (pow_nonneg alpha_range.1.le 4)]
    exact pow_le_one₀ alpha_range.1.le alpha_range.2)

end MostLikelyDelaunay.HullCapQuadrature
