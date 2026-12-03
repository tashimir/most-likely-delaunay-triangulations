-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.PlanarGaussian
import MostLikelyDelaunay.RadialProjectionPolar

open MeasureTheory Set
open scoped ENNReal
namespace MostLikelyDelaunay.GaussianAngle
noncomputable section

private def profile (r : ℝ) := ENNReal.ofReal (NormalCDF.alpha ^ 2 * Real.exp (-(r^2)/2))
private theorem profile_meas : Measurable profile := by unfold profile;fun_prop
private theorem radial_eq : PlanarGaussian.law = RadialProjection.law profile :=
  PlanarGaussian.law_eq_withDensity

theorem sector {E : Set ℂ} {A : Set ℝ} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (sub : A ⊆ Ioo (-Real.pi) Real.pi)
    (polar : ∀ p ∈ (Ioi (0:ℝ)) ×ˢ Ioo (-Real.pi) Real.pi, Complex.polarCoord.symm p ∈ E ↔ p.2 ∈ A) :
    PlanarGaussian.law.real E = volume.real A / (2*Real.pi) := by
  classical
  let ang := Ioo (-Real.pi) Real.pi
  let f := fun r : ℝ => ENNReal.ofReal r * profile r
  let M := ((Ioi (0:ℝ)) ×ˢ ang)
  have mf : Measurable f := measurable_id.ennreal_ofReal.mul profile_meas
  have mA : Measurable (fun p : ℝ×ℝ => A.indicator (fun _ => f p.1) p.2) := by
    change Measurable (fun p : ℝ×ℝ => if p.2 ∈ A then f p.1 else 0)
    exact Measurable.ite (measurable_snd hA) (mf.comp measurable_fst) measurable_const
  let F := E.indicator (fun z : ℂ => profile ‖z‖)
  have pol := Complex.lintegral_comp_polarCoord_symm F
  have same : ∀ p ∈ M, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
      A.indicator (fun _ => f p.1) p.2 := by
    intro p hp
    have h := polar p hp
    have r : 0 < p.1 := hp.1
    by_cases a : p.2 ∈ A
    · simp only [F,Set.indicator_of_mem (h.mpr a),Set.indicator_of_mem a, f,
        Complex.norm_polarCoord_symm,abs_of_pos r];rfl
    · simp only [F,Set.indicator_of_notMem (mt h.mp a),Set.indicator_of_notMem a,smul_zero]
  change (∫⁻ p in M, _) = _ at pol
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) same] at pol
  have area : PlanarGaussian.law E = RadialProjection.weighted profile * volume A := by
    rw [radial_eq,RadialProjection.law,withDensity_apply _ hE,←lintegral_indicator hE]
    rw [←pol]
    change (∫⁻ p in (Ioi (0:ℝ)) ×ˢ ang, A.indicator (fun _ => f p.1) p.2 ∂(volume:Measure (ℝ×ℝ))) = _
    rw [Measure.volume_eq_prod,setLIntegral_prod _ mA.aemeasurable]
    have narrow : A ∩ ang = A := Set.inter_eq_left.mpr sub
    simp only [lintegral_indicator_const hA,Measure.restrict_apply hA,narrow,
      RadialProjection.weighted,lintegral_mul_const _ mf]
    rfl
  have : IsProbabilityMeasure (RadialProjection.law profile) := radial_eq ▸ inferInstance
  have norm := congrArg ENNReal.toReal (RadialProjection.polar_normalization profile_meas)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_one] at norm
  rw [measureReal_def,area,ENNReal.toReal_mul]
  apply (eq_div_iff (by positivity : (2*Real.pi)≠0)).mpr
  change _ = (volume A).toReal
  calc _ = ((RadialProjection.weighted profile).toReal*(2*Real.pi))*(volume A).toReal := by ring
       _ = _ := by rw [norm,one_mul]

def rightSector (k : ℝ) : Set ℂ := {z | 0<z.re ∧ |z.im| < k*z.re}

theorem rightSector_meas (k : ℝ) : MeasurableSet (rightSector k) :=
  (measurableSet_lt measurable_const Complex.continuous_re.measurable).inter
    (measurableSet_lt Complex.continuous_im.abs.measurable (measurable_const.mul Complex.continuous_re.measurable))

private theorem polar_right {k : ℝ} (a : ℝ) (ha : a ∈ Ioo (-Real.pi) Real.pi) :
    (0 < Real.cos a ∧ |Real.sin a| < k * Real.cos a) ↔ a ∈ Ioo (-Real.arctan k) (Real.arctan k) := by
  have top := Real.arctan_lt_pi_div_two k
  have angle (pos : 0 < Real.cos a) : a ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · by_contra! bad
      have h := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -a) (by linarith)
        (by linarith [ha.1,Real.pi_pos])
      rw [Real.cos_neg] at h
      linarith
    · by_contra! bad
      linarith [Real.cos_nonpos_of_pi_div_two_le_of_le bad (by linarith [ha.2,Real.pi_pos])]
  have iff' (hx : a ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
      |Real.sin a| < k * Real.cos a ↔ a ∈ Ioo (-Real.arctan k) (Real.arctan k) := by
    have cospos := Real.cos_pos_of_mem_Ioo hx
    have t := Real.arctan_tan hx.1 hx.2
    rw [←div_lt_iff₀ cospos,←abs_of_pos cospos,←abs_div,←Real.tan_eq_sin_div_cos,abs_lt]
    change _ ↔ -Real.arctan k < a ∧ a < Real.arctan k
    rw [←t,←Real.arctan_neg,Real.arctan_lt_arctan_iff,Real.arctan_lt_arctan_iff]
    rw [Real.tan_arctan]
  constructor
  · rintro ⟨c,s⟩
    exact (iff' (angle c)).mp s
  · intro bound
    have hx : a ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [bound.1],by linarith [bound.2]⟩
    exact ⟨Real.cos_pos_of_mem_Ioo hx,(iff' hx).mpr bound⟩

theorem rightSector_law {k : ℝ} (hk : 0 < k) :
    PlanarGaussian.law.real (rightSector k) = Real.arctan k / Real.pi := by
  let a := Real.arctan k
  have a_pos : 0<a := Real.arctan_pos.mpr hk
  have a_lt := Real.arctan_lt_pi_div_two k
  have prob := sector (E := rightSector k) (A := Ioo (-a) a)
    (rightSector_meas k) measurableSet_Ioo (fun r hr =>
      ⟨by dsimp [a] at hr;linarith [hr.1,Real.pi_pos],by dsimp [a] at hr;linarith [hr.2,Real.pi_pos]⟩) ?_
  · rw [Real.volume_real_Ioo_of_le (by linarith)] at prob
    rw [prob];unfold a;ring
  · intro p hp
    have rad := hp.1
    change 0 < p.1 at rad
    change ((0 < (Complex.polarCoord.symm p).re) ∧ |(Complex.polarCoord.symm p).im| < k*(Complex.polarCoord.symm p).re) ↔ _
    simp only [Complex.polarCoord_symm_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im, zero_mul,mul_zero,zero_add,add_zero,
      sub_zero,mul_one,abs_mul,abs_of_pos rad, mul_pos_iff_of_pos_left rad]
    rw [←mul_assoc, mul_comm k p.1,mul_assoc,mul_lt_mul_iff_right₀ rad]
    exact polar_right p.2 hp.2

theorem doubleSector_law {k : ℝ} (hk : 0 < k) :
    PlanarGaussian.law.real {z : ℂ | |z.im| < k * |z.re|} = 2*Real.arctan k / Real.pi := by
  let E := rightSector k
  have neg_mp : MeasurePreserving Neg.neg PlanarGaussian.law PlanarGaussian.law := by
    rw [radial_eq]
    exact RadialProjection.preserves _ profile_meas (LinearIsometryEquiv.neg ℝ)
  have symmetry : PlanarGaussian.law.real (Neg.neg ⁻¹' E) = PlanarGaussian.law.real E := by
    exact congrArg ENNReal.toReal (neg_mp.measure_preimage (s := E) (rightSector_meas k).nullMeasurableSet)
  have disj : Disjoint E (Neg.neg ⁻¹' E) := by
    apply Set.disjoint_left.mpr
    intro z hp hn
    have a : 0<z.re := hp.1
    have b : 0< -z.re := hn.1
    linarith
  have eqn : {z : ℂ | |z.im| < k * |z.re|} = E ∪ Neg.neg ⁻¹' E := by
    ext z
    change _ ↔ (0<z.re ∧ _) ∨ (0<(-z).re ∧ _)
    simp only [Set.mem_ofPred_eq,Complex.neg_re,Complex.neg_im,abs_neg]
    rcases lt_trichotomy z.re 0 with h|h|h
    · simp [h,abs_of_neg h,h.not_gt]
    · simp [h]
    · simp [h,abs_of_pos h,h.not_gt]
  rw [eqn, measureReal_union disj (measurable_neg (rightSector_meas k)),symmetry,rightSector_law hk];ring

private theorem angle_identity : 2*Real.arctan (Real.sqrt 2) - Real.pi/2 = Real.arcsin (1/3) := by
  let a := Real.arctan (Real.sqrt 2)
  have a0 : 0<a := Real.arctan_pos.mpr (by positivity)
  have ap : a < Real.pi/2 := Real.arctan_lt_pi_div_two _
  apply (Real.arcsin_eq_of_sin_eq ?_ ?_).symm
  · change Real.sin (2*a - Real.pi/2) = 1/3
    rw [Real.sin_sub_pi_div_two,Real.cos_two_mul,show Real.cos a = 1 / Real.sqrt (1+(Real.sqrt 2)^2)
        from Real.cos_arctan _]
    norm_num [div_pow,Real.sq_sqrt]
  · exact ⟨by linarith,by linarith⟩

theorem edge_angle :
    PlanarGaussian.law.real {z : ℂ | |z.im| < Real.sqrt 2 * |z.re|} =
      1/2 + Real.arcsin (1/3)/Real.pi := by
  rw [doubleSector_law (by positivity)]
  field_simp [Real.pi_pos.ne']
  linarith only [angle_identity]

end
end MostLikelyDelaunay.GaussianAngle
