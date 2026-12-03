-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTriangleIntegral
import MostLikelyDelaunay.HullCapIntegral
import MostLikelyDelaunay.HullCapTail

namespace MostLikelyDelaunay.HullCapMass
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullTriangleMap
open HullCapIntegral HullAntiConcentration

noncomputable def pdf (p : Point) : ℝ :=
  NormalCDF.alpha^2*Real.exp (-(p.1^2+p.2^2)/2)

theorem density_integral (S : Set Point) (g : Point→ℝ) :
    (∫ z in S,g z ∂standardPair)=∫ z in S,pdf z*g z := by
  let f (p:Point) := gaussianPDF 0 1 p.1*gaussianPDF 0 1 p.2
  have fm : Measurable f := ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
    ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have val (p:Point) : (f p).toReal=pdf p := by
    simp only [f,gaussianPDF,ENNReal.toReal_mul,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..)]
    rw [NormalCDF.density,NormalCDF.density,pdf]
    rw [show -(p.1^2+p.2^2)/2= -(p.1^2)/2+ -(p.2^2)/2 by ring,Real.exp_add]
    ring
  have measure_eq : standardPair=volume.withDensity f := by
    unfold standardPair
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,prod_withDensity (measurable_gaussianPDF ..) (measurable_gaussianPDF ..),←Measure.volume_eq_prod]
  rw [measure_eq,setIntegral_withDensity_eq_setIntegral_toReal_smul' S fm]
  · simp only [val,smul_eq_mul]
  · exact ae_of_all _ fun p=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

noncomputable def left (F : Frame) : Point := F.offset-(F.length/2) • F.tangent
noncomputable def right (F : Frame) : Point := F.offset+(F.length/2) • F.tangent
noncomputable def tip (F : Frame) (h v : ℝ) : Point := F.offset+F.scale • (h • F.normal+v • F.tangent)

noncomputable def triangle (F : Frame) (h v : ℝ) := convexHull ℝ ({left F,right F,tip F h v}:Set Point)

theorem area (F : Frame) (h v : ℝ) :
    orient (left F) (right F) (tip F h v)=F.length*F.scale*h*
      (F.tangent.1*F.normal.2-F.tangent.2*F.normal.1) := by
  unfold orient left right tip
  simp [smul_eq_mul]
  ring

theorem mass (F : Frame) {h : ℝ} (v : ℝ) (len : 0<F.length) (scale : 0<F.scale) (height : 0<h)
    (frame : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) :
    standardPair.real (triangle F h v) =
    ∫ z in square, ((1-z.1)*(F.length*F.scale*h))*
      pdf (atPoint (left F) (right F) (tip F h v) z) := by
  have probability (S : Set Point) : standardPair.real S=∫ z in S,pdf z := by
    simpa [setIntegral_const] using (density_integral S (fun _=>1))
  have ma : |orient (left F) (right F) (tip F h v)|=F.length*F.scale*h := by
    rw [area,abs_mul,frame,mul_one,abs_of_pos (by positivity)]
  have op : orient (left F) (right F) (tip F h v)≠0 := fun z=>by rw [z,abs_zero] at ma; linarith [mul_pos (mul_pos len scale) height]
  rw [probability,triangle,HullTriangleIntegral.integral _ _ _ op,ma]

end MostLikelyDelaunay.HullCapMass
