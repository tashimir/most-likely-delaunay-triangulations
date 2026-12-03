-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RadialProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory
open scoped InnerProductSpace

namespace MostLikelyDelaunay.EllipticProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def scale (M : E →L[ℝ] E) (n : E) := ‖M.adjoint n‖

theorem scale_neg (M : E →L[ℝ] E) (n : E) : scale M (-n)=scale M n := by
  simp [scale]

theorem scale_lipschitz (M : E →L[ℝ] E) (n n' : E) : |scale M n-scale M n'| ≤ ‖M‖*‖n-n'‖ := by
  have le := M.adjoint.le_opNorm (n-n')
  rw [map_sub,LinearIsometryEquiv.norm_map] at le
  exact (abs_norm_sub_norm_le _ _).trans le

theorem ratio_close (M : E →L[ℝ] E) {d v : E} {t : ℝ} (sd : 0 < scale M d)
    (delta : ‖v-d‖ ≤ 2*t) : |scale M v / scale M d - 1| ≤ ‖M‖*(2*t)/scale M d := by
  rw [div_sub_one sd.ne', abs_div, abs_of_pos sd]
  exact div_le_div_of_nonneg_right ((scale_lipschitz M v d).trans
    (mul_le_mul_of_nonneg_left delta (norm_nonneg _))) sd.le

theorem scale_bounds (M : E ≃L[ℝ] E) {n : E} (hn : ‖n‖=1) :
    0<scale (M : E →L[ℝ] E) n ∧ ‖(M.symm : E →L[ℝ] E)‖⁻¹ ≤ scale (M : E →L[ℝ] E) n ∧
    scale (M : E →L[ℝ] E) n ≤ ‖(M : E →L[ℝ] E)‖ := by
  let A := (M : E →L[ℝ] E)
  let B := (M.symm : E →L[ℝ] E)
  have comp : B.adjoint (A.adjoint n)=n := by
    apply ext_inner_right ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (inner ℝ n) (M.apply_symm_apply z)
  have lower := B.adjoint.le_opNorm (A.adjoint n)
  rw [comp,hn,LinearIsometryEquiv.norm_map] at lower
  have upper := A.adjoint.le_opNorm n
  rw [hn,mul_one,LinearIsometryEquiv.norm_map] at upper
  have pp : 0<‖B‖ := by
    by_contra! bad
    have := le_antisymm bad (norm_nonneg B)
    norm_num [this] at lower
  have ps : 0<‖A.adjoint n‖ := by
    by_contra! bad
    have := le_antisymm bad (norm_nonneg _)
    norm_num [this] at lower
  refine ⟨ps,?_,upper⟩
  change ‖B‖⁻¹ ≤ ‖A.adjoint n‖
  apply (inv_le_iff_one_le_mul₀ pp).2
  first | exact lower | simpa only [mul_comm] using lower

variable [MeasurableSpace E] [BorelSpace E]

theorem projection_law (ν : Measure E) (μ : Measure ℝ)
    (common : ∀ w : E, ‖w‖=1 → ν.map (fun z => inner ℝ w z)=μ)
    (M : E →L[ℝ] E) (n : E) (h : 0<scale M n) :
    (ν.map M).map (fun z => inner ℝ n z) = μ.map (fun x : ℝ => scale M n * x) := by
  let v := M.adjoint n
  let w := (‖v‖⁻¹ : ℝ) • v
  have pos : 0<‖v‖ := h
  have unit : ‖w‖=1 := by
    dsimp [w]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
  have reconstruct : (‖v‖ : ℝ) • w=v := by
    dsimp [w]; rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have mn : Measurable (fun z : E => inner ℝ n z) := (continuous_const.inner continuous_id).measurable
  have mw : Measurable (fun z : E => inner ℝ w z) := (continuous_const.inner continuous_id).measurable
  have ms : Measurable (fun z : ℝ => scale M n * z) := measurable_const.mul measurable_id
  rw [← common w unit, Measure.map_map mn M.continuous.measurable, Measure.map_map ms mw]
  congr 1
  funext z
  change inner ℝ n (M z) = ‖v‖*inner ℝ w z
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ v z=_
  calc _ = inner ℝ (‖v‖ • w) z := congrArg (fun y => inner ℝ y z) reconstruct.symm
       _ = _ := real_inner_smul_left ..

theorem image_unit_law (ν : Measure E) (μ : Measure ℝ)
    (common : ∀ w : E, ‖w‖=1 → ν.map (fun z => inner ℝ w z)=μ)
    (M : E ≃L[ℝ] E) {n : E} (hn : ‖n‖=1) :
    ((ν.map M).map (fun z => inner ℝ n z)) = μ.map (fun x : ℝ => scale (M : E →L[ℝ] E) n*x) :=
  projection_law ν μ common (M : E →L[ℝ] E) n (scale_bounds M hn).1

end MostLikelyDelaunay.EllipticProjection
