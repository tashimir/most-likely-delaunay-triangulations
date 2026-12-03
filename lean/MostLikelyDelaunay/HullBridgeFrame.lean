-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTuningScales
import MostLikelyDelaunay.HullGaussianRegion
import MostLikelyDelaunay.GaussianEdge

namespace MostLikelyDelaunay.HullBridgeFrame
open scoped Pointwise
open MeasureTheory ProbabilityTheory Set IncirclePolynomial
open HullAntiConcentration HullCapIntegral HullCapMass HullConditional
open HullTuningTriangle HullTuningScales HullGaussianRegion

noncomputable def rot (t z : Point) : Point := (t.2*z.1-t.1*z.2,t.1*z.1+t.2*z.2)

theorem rot_preserves {t : Point} (ht : t.1^2+t.2^2=1) :
    MeasurePreserving (rot t) standardPair standardPair := by
  let w : ℂ := ⟨t.2,t.1⟩
  have hw : ‖w‖=1 := by
    have sq : ‖w‖^2=1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change t.2*t.2+t.1*t.1=1
      linear_combination ht
    nlinarith [norm_nonneg w]
  have mp := GaussianEdge.standardPair.symm.comp
    ((GaussianEdge.invariant (GaussianEdge.rotate w hw)).comp
      GaussianEdge.standardPair)
  change MeasurePreserving (rot t) GaussianEdge.pair GaussianEdge.pair
  convert mp using 1
  funext p
  apply Prod.ext
  · change t.2*p.1-t.1*p.2=t.2*p.1-t.1*p.2
    rfl
  · change t.1*p.1+t.2*p.2=t.2*p.2+t.1*p.1
    ring

noncomputable def rotEquiv {t : Point} (ht : t.1^2+t.2^2=1) : Point ≃ᵐ Point where
  toFun := rot t
  invFun := rot (-t.1,t.2)
  left_inv z := by
    apply Prod.ext
    · change t.2*(t.2*z.1-t.1*z.2)-(-t.1)*(t.1*z.1+t.2*z.2)=z.1
      linear_combination z.1*ht
    · change (-t.1)*(t.2*z.1-t.1*z.2)+t.2*(t.1*z.1+t.2*z.2)=z.2
      linear_combination z.2*ht
  right_inv z := by
    apply Prod.ext
    · change t.2*(t.2*z.1-(-t.1)*z.2)-t.1*((-t.1)*z.1+t.2*z.2)=z.1
      linear_combination z.1*ht
    · change t.1*(t.2*z.1-(-t.1)*z.2)+t.2*((-t.1)*z.1+t.2*z.2)=z.2
      linear_combination z.2*ht
  measurable_toFun := by change Measurable (rot t); unfold rot; fun_prop
  measurable_invFun := by change Measurable (rot (-t.1,t.2)); unfold rot; fun_prop

structure Describes (F : Frame) (a b o : Point) : Prop where
  atA : HullCapMass.left F=a-o
  atB : HullCapMass.right F=b-o
  unit : F.tangent.1^2+F.tangent.2^2=1
  turn : F.normal=(F.tangent.2,-F.tangent.1)
  positive : 0<F.length

theorem coords {F : Frame} {a b o : Point} (hF : Describes F a b o) :
    F.offset.1=(a.1+b.1)/2-o.1 ∧ F.offset.2=(a.2+b.2)/2-o.2 ∧
    b.1-a.1=F.length*F.tangent.1 ∧ b.2-a.2=F.length*F.tangent.2 := by
  have l1 := congrArg Prod.fst hF.atA
  have l2 := congrArg Prod.snd hF.atA
  have r1 := congrArg Prod.fst hF.atB
  have r2 := congrArg Prod.snd hF.atB
  simp only [HullCapMass.left,HullCapMass.right,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at l1 l2 r1 r2
  exact ⟨by linear_combination (l1+r1)/2,by linear_combination (l2+r2)/2,
    by linear_combination l1-r1,by linear_combination l2-r2⟩

theorem crossing_preimage (F : Frame) {a b o c : Point} (hF : Describes F a b o) {s : ℝ}
    (hs : 0<s) (hc : c=(1/2:ℝ)•a+(1/2:ℝ)•b+(s*F.shift)•F.normal) :
    crosses a b c s=rot F.tangent ⁻¹' opened F := by
  obtain ⟨_,_,d1,d2⟩ := coords hF
  have ht := hF.unit
  have hn := hF.turn
  ext z
  change orient a b (c+s•z)<0 ↔ 0<(rot F.tangent z).1+F.shift
  have key : orient a b (c+s•z)= -(F.length*s)*((rot F.tangent z).1+F.shift) := by
    subst hc
    rw [hn]
    simp only [orient,rot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (-(s*F.shift*F.tangent.1)+s*z.2)*d1+(-(s*F.shift*F.tangent.2)-s*z.1)*d2-
      (F.length*s*F.shift)*ht
  rw [key,neg_mul,neg_lt_zero]
  exact mul_pos_iff_of_pos_left (mul_pos hF.positive hs)

theorem crossing_probability (F : Frame) {a b o c : Point} (hF : Describes F a b o) {s : ℝ}
    (hs : 0<s) (hc : c=(1/2:ℝ)•a+(1/2:ℝ)•b+(s*F.shift)•F.normal) :
    standardPair.real (crosses a b c s)=NormalCDF.phi F.shift := by
  rw [crossing_preimage F hF hs hc,←opening_probability F]
  exact congrArg ENNReal.toReal
    ((rot_preserves hF.unit).measure_preimage (open_meas F).nullMeasurableSet)

theorem cap_section (F : Frame) {a b o c : Point} (hF : Describes F a b o) (s : ℝ)
    (hc : c=(1/2:ℝ)•a+(1/2:ℝ)•b+(s*F.shift)•F.normal) (z : Point) :
    Prod.mk z ⁻¹' randomCap a b c o s=
      triangle (scaled F s) ((rot F.tangent z).1+F.shift) (rot F.tangent z).2 := by
  obtain ⟨hx,hy,_,_⟩ := coords hF
  have ht := hF.unit
  have hn := hF.turn
  have shift : {y : Point | o+y∈convexHull ℝ ({a,b,c+s•z}:Set Point)} =
      (-o) +ᵥ convexHull ℝ ({a,b,c+s•z}:Set Point) := by
    ext y
    rw [Set.mem_vadd_set_iff_neg_vadd_mem,neg_neg,vadd_eq_add]
    rfl
  have tipEq : -o+(c+s•z)=tip (scaled F s) ((rot F.tangent z).1+F.shift) (rot F.tangent z).2 := by
    subst hc
    apply Prod.ext
    · simp only [tip,scaled,rot,hn,Prod.fst_add,Prod.fst_neg,Prod.smul_fst,smul_eq_mul]
      linear_combination -hx-(s*z.1)*ht
    · simp only [tip,scaled,rot,hn,Prod.snd_add,Prod.snd_neg,Prod.smul_snd,smul_eq_mul]
      linear_combination -hy-(s*z.2)*ht
  change {y : Point | o+y∈convexHull ℝ ({a,b,c+s•z}:Set Point)}=_
  rw [shift,←convexHull_vadd]
  simp only [Set.vadd_set_insert,Set.vadd_set_singleton,vadd_eq_add]
  rw [tipEq,neg_add_eq_sub,neg_add_eq_sub,←hF.atA,←hF.atB]
  rfl

theorem cap_integral (F : Frame) {a b o c : Point} (hF : Describes F a b o) {s : ℝ}
    (hs : 0<s) (hc : c=(1/2:ℝ)•a+(1/2:ℝ)•b+(s*F.shift)•F.normal) :
    (∫ z in crosses a b c s,standardPair.real (Prod.mk z ⁻¹' randomCap a b c o s) ∂standardPair)=
      ∫ z in opened F,capMass (scaled F s) z ∂standardPair := by
  have fibre (z : Point) : standardPair.real (Prod.mk z ⁻¹' randomCap a b c o s)=
      capMass (scaled F s) (rot F.tangent z) := by
    rw [cap_section F hF s hc z]
    rfl
  simp only [fibre]
  rw [crossing_preimage F hF hs hc]
  exact (rot_preserves hF.unit).setIntegral_preimage_emb (rotEquiv hF.unit).measurableEmbedding _ _

theorem cap_mean (F : Frame) {a b o c : Point} (hF : Describes F a b o) {s : ℝ}
    (hs : 0<s) (hc : c=(1/2:ℝ)•a+(1/2:ℝ)•b+(s*F.shift)•F.normal) :
    (∫ z in crosses a b c s,standardPair.real (Prod.mk z ⁻¹' randomCap a b c o s) ∂standardPair)/
      standardPair.real (crosses a b c s)=weight F s := by
  rw [cap_integral F hF hs hc,crossing_probability F hF hs hc,←opening_probability F]
  rfl

end MostLikelyDelaunay.HullBridgeFrame
