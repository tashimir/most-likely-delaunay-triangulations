-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTuningTriangle

set_option maxHeartbeats 900000

namespace MostLikelyDelaunay.HullTuningScales
open MeasureTheory ProbabilityTheory Set IncirclePolynomial NormalCDF
open HullAntiConcentration HullCapMass HullCapIntegral
open HullConditional HullTuningTriangle HullTuningDensity

local instance : IsProbabilityMeasure standardPair := inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

noncomputable def weight (F : Frame) (s : ℝ) : ℝ :=
  (∫ z in opened F, capMass (scaled F s) z ∂standardPair) / standardPair.real (opened F)

theorem integrable_cap (F : Frame) : Integrable (capMass F) standardPair := by
  let : IsProbabilityMeasure standardPair := inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  let H : Set (Point×Point) := {p | p.2∈triangle F (p.1.1+F.shift) p.1.2}
  have hm : MeasurableSet H := (HullEvents.cap_event (left F) (right F)).preimage
    (show Measurable (fun p:Point×Point=>(tip F (p.1.1+F.shift) p.1.2,p.2)) by unfold tip;fun_prop)
  apply (integrable_const (1:ℝ)).mono'
  · exact (measurable_measure_prodMk_left (ν:=standardPair) hm).ennreal_toReal.aestronglyMeasurable
  · exact ae_of_all _ fun z=> by simp [capMass,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]

theorem open_meas (F : Frame) : MeasurableSet (opened F) :=
  (show Measurable (fun z:Point => z.1 + F.shift) by fun_prop) measurableSet_Ioi

private theorem moments :
    Integrable (fun z:Point=>z.1) standardPair ∧ Integrable (fun z:Point=>z.1^2) standardPair ∧
    (∫ z:Point,z.1^2 ∂standardPair)=1 :=by
  let μ:=gaussianReal 0 1
  have fst:=measurePreserving_fst (μ:=μ) (ν:=μ)
  have v : MemLp id 2 μ := memLp_id_gaussianReal 2
  have var:=variance_eq_sub v
  rw [variance_id_gaussianReal,show (∫ x:ℝ,id x ∂μ)=0 from integral_id_gaussianReal] at var
  have e:(∫ x:ℝ,x^2 ∂μ)=1 :=by simpa [Pi.pow_apply] using var.symm
  have sq : Integrable (fun x:ℝ=>x^2) μ:=v.integrable_sq
  refine ⟨fst.integrable_comp_of_integrable (v.integrable (by norm_num)),fst.integrable_comp_of_integrable sq,?_⟩
  rw [←e,←fst.map_eq,integral_map fst.measurable.aemeasurable (show AEStronglyMeasurable (fun x:ℝ=>x^2) _ by fun_prop)]
  rfl

theorem mean_height (F : Frame) (shift : |F.shift|≤1/4) :
    (∫ z in opened F,z.1+F.shift ∂standardPair) < 2*standardPair.real (opened F) :=by
  let I:=opened F
  let P:=standardPair.real I
  have prob:1/3≤P:=opening_lower F shift
  obtain ⟨int1,int2,one⟩:=moments
  have q:(∫ z in I,z.1^2 ∂standardPair)≤1:= by
    rw [←one];exact setIntegral_le_integral int2 (ae_of_all _ fun z=>sq_nonneg z.1)
  have h :=setIntegral_mono_on (s:=I) (int1.add (integrable_const F.shift)).integrableOn
    (((int2.const_mul (2/7)).add (integrable_const (9/8:ℝ))).integrableOn) (open_meas F)
    (fun (z:Point) (_:z∈I)=>show z.1+F.shift≤2/7*z.1^2+9/8 by
      nlinarith [sq_nonneg (z.1-7/4),(abs_le.mp shift).2])
  change (∫ z in I,z.1+F.shift ∂standardPair) ≤ ∫ z in I, (2/7)*z.1^2+9/8 ∂standardPair at h
  rw [integral_add (int2.const_mul _).integrableOn (integrable_const _),integral_const_mul,setIntegral_const,smul_eq_mul] at h
  change _<2*P
  change _≤_*_+P*_ at h
  linarith

theorem zero (F : Frame) (len : 0<F.length)
    (det : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) : weight F 0=0 :=by
  have H : ∀z∈opened F,capMass (scaled F 0) z=0 :=by
    intro z hz
    have vol:=tri_volume F z.2 len (s:=0) le_rfl (show 0<z.1+F.shift from hz) det
    have b:=region_mass _ (compact F 0 (z.1+F.shift) z.2)
    rw [vol] at b
    change standardPair.real (tri F 0 (z.1+F.shift) z.2)=0
    exact le_antisymm (by simpa using b) measureReal_nonneg
  simp only [weight, setIntegral_congr_fun (open_meas F) H, integral_zero,zero_div]

theorem increasing_lipschitz (F : Frame) {s t : ℝ} (hs : 0≤s) (st : s≤t)
    (len : 0<F.length) (shift : |F.shift|≤1/4)
    (det : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1) :
    0≤weight F t-weight F s ∧ weight F t-weight F s≤F.length*(t-s)/4 :=by
  let I:=opened F
  let P:=standardPair.real I
  have pp : 0<P := by have:=opening_lower F shift;dsimp [P,I];linarith
  let f:=fun z=>capMass (scaled F t) z-capMass (scaled F s) z
  have fi : Integrable f standardPair := (integrable_cap _).sub (integrable_cap _)
  have h z (hz:z∈I) : 0≤f z ∧ f z ≤ (F.length*(t-s)/8)*(z.1+F.shift) :=by
    obtain ⟨a,b⟩:=increment F z.2 len hs st (show 0<z.1+F.shift from hz) det
    exact ⟨a,b.trans_eq (by ring)⟩
  have nn :=setIntegral_nonneg (μ:=standardPair) (open_meas F) (fun z hz=>(h z hz).1)
  have M:=setIntegral_mono_on fi.integrableOn ((moments.1.add (integrable_const F.shift)).const_mul (F.length*(t-s)/8)).integrableOn
    (open_meas F) (fun z hz=>(h z hz).2)
  rw [integral_const_mul] at M
  have a:=mul_le_mul_of_nonneg_left (mean_height F shift).le
    (show 0≤F.length*(t-s)/8 by positivity)
  have dif: weight F t-weight F s=(∫ z in I,f z ∂standardPair)/P :=by
    rw [weight,weight,←sub_div,integral_sub (integrable_cap _).integrableOn (integrable_cap _).integrableOn]
  rw [dif]
  exact ⟨div_nonneg nn pp.le,(div_le_iff₀ pp).2 ((M.trans a).trans_eq (by ring))⟩

theorem lower_endpoint (F : Frame) (U : ℕ) {s : ℝ} (sp : 0≤s) (len : 1≤F.length)
    (shift : |F.shift|≤1/4) (det : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1)
    (inside : ∀z∈goodDraw,∀p∈tri F s (z.1+F.shift) z.2,p.1^2+p.2^2≤(U:ℝ)^2) :
    s/(2:ℝ)^(U^2+14) ≤ weight F s :=by
  let c:ℝ:=1/2^(U^2+4)
  have cp : 0<c:=by dsimp [c];positivity
  have H (z) (hz : z∈goodDraw) : c*s/4≤capMass (scaled F s) z :=by
    let T:=tri F s (z.1+F.shift) z.2
    have height : 1/2≤z.1+F.shift := by linarith [hz.1.1,(abs_le.mp shift).1]
    have C:= compact F s (z.1+F.shift) z.2
    have A : s/4≤volume.real T :=by
      rw [tri_volume F _ (by linarith) sp (by linarith) det]
      have p:=mul_le_mul (a:=1) len height (by norm_num : (0:ℝ)≤1/2) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right p sp]
    have integ : IntegrableOn HullCapMass.pdf T :=
      (show Continuous HullCapMass.pdf by unfold HullCapMass.pdf;fun_prop).continuousOn.integrableOn_compact C
    have under:=setIntegral_mono_on (integrableOn_const (C:=c) (C.measure_ne_top (μ:=volume))) integ C.measurableSet
      (fun p hp=>pdf_floor (inside z hz p hp))
    have e:=density_integral T (fun _=>1)
    simp only [setIntegral_const,smul_eq_mul,mul_one] at e under
    change _≤standardPair.real T;rw [e]
    apply le_trans _ under
    nlinarith [mul_le_mul_of_nonneg_right A cp.le]
  have subset : goodDraw⊆opened F:=fun z hz=>show 0<z.1+F.shift by linarith [hz.1.1,(abs_le.mp shift).1]
  have sm:MeasurableSet goodDraw:=measurableSet_Icc.prod measurableSet_Icc
  have first:=setIntegral_mono_on (integrable_const (c*s/4)).integrableOn (integrable_cap _).integrableOn sm H
  rw [setIntegral_const,smul_eq_mul] at first
  have second:=setIntegral_mono_set (integrable_cap (scaled F s)).integrableOn (ae_of_all _ (fun _=>measureReal_nonneg)) subset.eventuallySubset
  have pp:=opening_lower F shift
  have unit:standardPair.real (opened F)≤1:=measureReal_le_one
  rw [weight]
  apply (le_div_iff₀ (by linarith)).2
  apply le_trans (mul_le_of_le_one_right (by positivity) unit)
  apply le_trans _ (first.trans second)
  have good := mul_le_mul_of_nonneg_right good_probability.le (show 0≤c*s/4 by positivity)
  apply le_trans _ good
  dsimp [c];rw [pow_add, pow_add]
  have nn := div_nonneg sp (show 0≤(2:ℝ)^(U^2) by positivity)
  convert mul_le_mul_of_nonneg_right (show (1:ℝ)/2^14≤1/(100*4*2^4) by norm_num) nn using 1 <;> ring

end MostLikelyDelaunay.HullTuningScales
