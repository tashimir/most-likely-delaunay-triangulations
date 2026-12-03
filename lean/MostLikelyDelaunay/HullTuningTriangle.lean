-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTuningDensity
open ProbabilityTheory

namespace MostLikelyDelaunay.HullTuningTriangle
open MeasureTheory Set IncirclePolynomial HullAntiConcentration HullCapIntegral
open HullCapMass HullTriangleMap HullTuningDensity

local instance : IsProbabilityMeasure standardPair := inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

def scaled (F : Frame) (s : ℝ) : Frame := {F with scale:=s}

noncomputable abbrev tri (F : Frame) (s h v : ℝ) := triangle (scaled F s) h v

theorem compact (F : Frame) (s h v : ℝ) : IsCompact (tri F s h v) :=
  ((finite_singleton _).insert _ |>.insert _).isCompact_convexHull ℝ

theorem nesting (F : Frame) {s t : ℝ} (hs : 0≤s) (st : s≤t) (h v : ℝ) :
    tri F s h v ⊆ tri F t h v :=by
  let A:=left F
  let B:=right F
  let T:=tip (scaled F t) h v
  let H:=convexHull ℝ ({A,B,T}:Set Point)
  have ha : A∈H:= subset_convexHull ℝ _ (by simp)
  have hb : B∈H:= subset_convexHull ℝ _ (by simp)
  have hc : T∈H:= subset_convexHull ℝ _ (by simp)
  have mid : F.offset∈H :=by
    have k:=(convex_convexHull ℝ _) ha hb (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
    convert k using 1
    apply Prod.ext <;> simp [A,B,left,right,smul_eq_mul] <;> ring
  by_cases ht : t=0
  · have e:s=t:=by linarith
    rw [e]
  have tp : 0<t:=lt_of_le_of_ne (hs.trans st) (Ne.symm ht)
  have f:s/t≤1:=(div_le_one tp).2 st
  have z:=(convex_convexHull ℝ _) mid hc (sub_nonneg.mpr f) (div_nonneg hs tp.le) (by ring)
  have tip_mem : tip (scaled F s) h v ∈H :=by
    convert z using 1
    apply Prod.ext <;> simp [T,tip,scaled,smul_eq_mul] <;> field_simp <;> ring
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  rcases hx with hx|hx|hx
  · rw [hx];exact ha
  · rw [hx];exact hb
  · rw [Set.mem_singleton_iff.mp hx];exact tip_mem

private theorem square_integral : (∫ x in square, 1-x.1)=1/2 :=by
  change (∫ x in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, 1-x.1)=_
  rw [Measure.volume_eq_prod]
  have z:=setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun x:ℝ=>1-x) (fun _:ℝ=>1) (Icc 0 1) (Icc 0 1)
  simp only [mul_one] at z
  rw [z,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [intervalIntegral.integral_sub (f:=fun _:ℝ=>1) (g:=fun x:ℝ=>x) intervalIntegrable_const (Continuous.intervalIntegrable continuous_id ..)]
  simp;norm_num

theorem volume_pos (F : Frame) {s h : ℝ} (v : ℝ) (len : 0<F.length) (sp : 0<s) (hp : 0<h)
    (det : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) :
    volume.real (tri F s h v) = F.length*s*h/2 := by
  let G:=scaled F s
  have a : |orient (left G) (right G) (tip G h v)|=F.length*s*h :=by
    rw [HullCapMass.area,abs_mul,show |G.tangent.1*G.normal.2-G.tangent.2*G.normal.1|=1 from det,mul_one]
    exact abs_of_pos (mul_pos (mul_pos len sp) hp)
  have op:orient (left G) (right G) (tip G h v)≠0 :=fun e=>by rw [e,abs_zero] at a;linarith [mul_pos (mul_pos len sp) hp]
  have rem:=HullTriangleIntegral.integral _ _ _ op (fun _=>1)
  change volume.real (convexHull ℝ ({left G,right G,tip G h v}:Set Point))=_
  simp only [setIntegral_const,smul_eq_mul,mul_one,a,integral_mul_const,square_integral] at rem
  linarith

theorem tri_volume (F : Frame) {s h : ℝ} (v : ℝ) (len : 0<F.length) (sp : 0≤s) (hp : 0<h)
    (det : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) :
    volume.real (tri F s h v) = F.length*s*h/2 :=by
  rcases eq_or_lt_of_le sp with eq|lt
  · subst s
    simp only [mul_zero,zero_mul,zero_div]
    apply le_antisymm _ measureReal_nonneg
    by_contra! hn
    let t:=volume.real (tri F 0 h v)/(F.length*h)
    have tp: 0<t:=div_pos hn (mul_pos len hp)
    have incl:=nesting F (s:=0) (t:=t) le_rfl tp.le h v
    have b:=measureReal_mono (μ:=volume) incl (compact F t h v).measure_ne_top
    rw [volume_pos F v len tp hp det] at b
    have rt:t*(F.length*h)=volume.real (tri F 0 h v):=div_mul_cancel₀ _ (ne_of_gt (mul_pos len hp))
    nlinarith
  · exact volume_pos F v len lt hp det

theorem region_mass (S : Set Point) (c : IsCompact S) :
    standardPair.real S≤(1/4)*volume.real S :=by
  have p:=density_integral S (fun _=>1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at p
  rw [p,mul_comm]
  have ci : IntegrableOn HullCapMass.pdf S :=
    (show Continuous HullCapMass.pdf by unfold HullCapMass.pdf;fun_prop).continuousOn.integrableOn_compact c
  simpa only [setIntegral_const,smul_eq_mul] using
    setIntegral_mono_on ci (integrableOn_const c.measure_ne_top) c.measurableSet (fun x _=>pdf_le x)

theorem increment (F : Frame) {s t h : ℝ} (v : ℝ) (len : 0<F.length) (sp : 0≤s) (st : s≤t) (hp : 0<h)
    (det : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) :
    0 ≤ standardPair.real (tri F t h v)-standardPair.real (tri F s h v) ∧
    standardPair.real (tri F t h v)-standardPair.real (tri F s h v) ≤ F.length*(t-s)*h/8 :=by
  have incl:=nesting F sp st h v
  let S:=tri F t h v \ tri F s h v
  have sm : MeasurableSet S:=(compact F t h v).measurableSet.diff (compact F s h v).measurableSet
  have bfin:volume S≠⊤:=measure_ne_top_of_subset (sdiff_subset : S⊆tri F t h v) (compact F t h v).measure_ne_top
  have ci : IntegrableOn HullCapMass.pdf S :=
    ((show Continuous HullCapMass.pdf by unfold HullCapMass.pdf;fun_prop).continuousOn.integrableOn_compact (compact F t h v)).mono_set sdiff_subset
  have upper:=setIntegral_mono_on ci (integrableOn_const (C:=(1/4:ℝ)) bfin) sm (fun x _=>pdf_le x)
  have P:=density_integral S (fun _=>1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at P upper
  rw [←measureReal_sdiff incl (compact F s h v).measurableSet]
  refine ⟨measureReal_nonneg,(show standardPair.real S ≤ _ from P.trans_le upper).trans_eq ?_⟩
  dsimp [S]
  rw [measureReal_sdiff incl (compact F s h v).measurableSet (compact F t h v).measure_ne_top,
    tri_volume F v len (sp.trans st) hp det,tri_volume F v len sp hp det];ring

end MostLikelyDelaunay.HullTuningTriangle
