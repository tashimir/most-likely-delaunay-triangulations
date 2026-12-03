-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCapQuadrature
set_option maxHeartbeats 900000

namespace MostLikelyDelaunay.HullConditional
open IncirclePolynomial HullAntiConcentration HullCapMass HullRectangle
open HullCapIntegral HullCapTail HullCubature NormalCDF TaylorBounds
open MeasureTheory ProbabilityTheory Set

noncomputable def capMass (F : Frame) (z : Point) : ℝ :=
  standardPair.real (triangle F (z.1+F.shift) z.2)

def opened (F : Frame) : Set Point := {z|0<z.1+F.shift}

theorem opening_probability (F : Frame) : standardPair.real (opened F)=phi F.shift := by
  let μ:=gaussianReal 0 1
  have eq : opened F = (Prod.fst : Point→ℝ) ⁻¹' Ioi (-F.shift) := by
    ext z; change 0<z.1+F.shift ↔ -F.shift<z.1; constructor <;> intro h <;> linarith
  have law:=measurePreserving_fst (μ:=μ) (ν:=μ)
  rw [eq,←map_measureReal_apply_of_aemeasurable law.measurable.aemeasurable measurableSet_Ioi]
  change (Measure.map Prod.fst (μ.prod μ)).real (Ioi (-F.shift))=_
  rw [law.map_eq,←compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]
  change 1-phi (-F.shift)=_
  rw [symmetry];ring

private theorem opening_lower (F : Frame) (shift : |F.shift|≤1/4) :
    1/3≤standardPair.real (opened F) := by
  have root : 2≤Real.sqrt (2*Real.pi) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [Real.two_le_pi])
  have half : alpha≤1/2 := by
    unfold alpha;rw [one_div];exact inv_anti₀ (by norm_num) root
  have L:=Truncation.cdf_lipschitz_of_density (gaussianReal 0 1) (G:=1/2) (by norm_num)
    (gaussianPDF 0 1) (gaussianReal_of_var_ne_zero _ one_ne_zero) (ae_of_all _ (fun a=>?_)) F.shift 0
  · change |phi F.shift-phi 0|≤1/2*|F.shift-0| at L
    rw [at_zero,sub_zero,abs_le] at L
    rw [opening_probability];linarith [L.1]
  apply ENNReal.ofReal_le_ofReal
  rw [density]
  have ex : Real.exp (-(a^2)/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg a])
  exact (mul_le_mul_of_nonneg_left ex alpha_range.1.le).trans (by simpa using half)

private theorem integrable_cap (F : Frame) : Integrable (capMass F) standardPair := by
  let : IsProbabilityMeasure standardPair := inferInstanceAs
    (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  let H : Set (Point×Point) := {p | p.2∈triangle F (p.1.1+F.shift) p.1.2}
  have hm : MeasurableSet H := (HullEvents.cap_event (left F) (right F)).preimage
    (show Measurable (fun p:Point×Point=>(tip F (p.1.1+F.shift) p.1.2,p.2)) by unfold tip;fun_prop)
  apply (integrable_const (1:ℝ)).mono'
  · exact (measurable_measure_prodMk_left (ν:=standardPair) hm).ennreal_toReal.aestronglyMeasurable
  · exact ae_of_all _ fun z=> by simp [capMass,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]

private theorem split (F : Frame) (b : ℕ) :
    (∫ z in opened F,capMass F z ∂standardPair) =
    (∫ z in region (radius b) F.shift,capMass F z ∂standardPair)+
    ∫ z in discarded b F.shift,capMass F z ∂standardPair := by
  let R : ℝ := radius b
  let μ := gaussianReal 0 1
  have avoid : ∀ᵐ z ∂standardPair,z.1≠ -F.shift :=
    (measurePreserving_fst (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae
      ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (volume.ae_ne (-F.shift)))
  have union_eq : opened F =ᵐ[standardPair] region R F.shift ∪ discarded b F.shift := by
    filter_upwards [avoid] with z hz
    apply propext
    change (0<z.1+F.shift) ↔
      ((-F.shift≤z.1 ∧ z.1≤R-F.shift) ∧ -R≤z.2 ∧ z.2≤R) ∨
      (0<z.1+F.shift ∧ (R<z.1+F.shift ∨ R < |z.2|))
    rw [lt_abs]
    constructor
    · intro h
      by_cases w : z.1≤R-F.shift ∧ -R≤z.2 ∧ z.2≤R
      · exact Or.inl ⟨⟨by linarith,w.1⟩,w.2⟩
      · exact Or.inr ⟨h,by by_contra! k;apply w;exact ⟨by linarith [k.1],by linarith [k.2.2],k.2.1⟩⟩
    · rintro (⟨⟨l,_⟩,_⟩|⟨h,_⟩)
      · exact by linarith [lt_of_le_of_ne l (Ne.symm hz)]
      · exact h
  have disj : Disjoint (region R F.shift) (discarded b F.shift) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    change ((-F.shift≤z.1 ∧ z.1≤R-F.shift) ∧ -R≤z.2 ∧ z.2≤R) at hz
    change (0<z.1+F.shift ∧ (R<z.1+F.shift ∨ R < |z.2|)) at hw
    rcases hw.2 with h|h
    · linarith [hz.1.2]
    · exact h.not_ge (abs_le.mpr hz.2)
  have meas : MeasurableSet (discarded b F.shift) :=
    ((measurable_fst.add_const F.shift) measurableSet_Ioi).inter
      (((measurable_fst.add_const F.shift) measurableSet_Ioi).union
       ((show Measurable (fun p:Point=>|p.2|) by fun_prop) measurableSet_Ioi))
  rw [Measure.restrict_congr_set union_eq,setIntegral_union disj meas
    (integrable_cap F).integrableOn (integrable_cap F).integrableOn]

theorem conditional_error (F : Frame) {U : ℕ} (bound : Bounds F U)
    (length : 0<F.length) (scale : 0<F.scale)
    (frame : |F.tangent.1*F.normal.2-F.tangent.2*F.normal.1|=1)
    (shift : |F.shift|≤1/4) (q : ℕ) :
    let b:=q+2
    let R:=radius b
    let P:=∫ x,prefactor F R (alpha^4) x*partialExp (degree (budget U R b)) (-exponent F R x) ∂box
    |((∫ z in opened F,capMass F z ∂standardPair)-P)/standardPair.real (opened F)|≤1/(2:ℝ)^q := by
  dsimp only
  let p:=standardPair.real (opened F)
  have opening:=opening_lower F shift
  let b:=q+2
  let R:=radius b
  let P:=∫ x,prefactor F R (alpha^4) x*partialExp (degree (budget U R b)) (-exponent F R x) ∂box
  let A:=∫ z in region R F.shift,capMass F z ∂standardPair
  let T:=∫ z in discarded b F.shift,capMass F z ∂standardPair
  let : IsProbabilityMeasure standardPair := inferInstanceAs
    (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have pp : 0<p := by dsimp [p];linarith
  have tp : 0≤T := integral_nonneg (fun _=>measureReal_nonneg)
  have tr : |A-P|≤1/(2:ℝ)^b :=
    HullCapQuadrature.polynomial_error F bound (by dsimp [R,radius];omega) length scale frame b
  have ta : T/p≤1/(2:ℝ)^b := discarded_cap_integral b bound.shift opening (capMass F)
    (integrable_cap F).integrableOn (fun _ _=>measureReal_le_one)
  have k := (div_le_iff₀ pp).mp ta
  have hm : 1/(2:ℝ)^b ≤ 3*(1/(2:ℝ)^b)*p := by
    have h : 1/3≤p := opening
    nlinarith [mul_nonneg (show 0≤1/(2:ℝ)^b by positivity) (sub_nonneg.mpr h)]
  rw [split F b]
  change |(A+T-P)/p| ≤ _
  rw [abs_div,abs_of_pos pp,div_le_iff₀ pp]
  calc
    |A+T-P| = |(A-P)+T| := by ring_nf
    _ ≤ |A-P|+|T| := abs_add_le ..
    _ ≤ 1/(2:ℝ)^b + (1/(2:ℝ)^b)*p := by rw [abs_of_nonneg tp];gcongr
    _ ≤ (4*(1/(2:ℝ)^b))*p := by linarith
    _ = _ := by dsimp [b];rw [pow_add];ring

end MostLikelyDelaunay.HullConditional
