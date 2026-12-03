-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.Elliptic
import MostLikelyDelaunay.DecisionCell

namespace MostLikelyDelaunay.EllipticRanges
open EllipticProjection DecisionCell

noncomputable def condition (M : ℂ ≃L[ℝ] ℂ) : ℝ := ‖(M : ℂ →L[ℝ] ℂ)‖ * ‖(M.symm : ℂ →L[ℝ] ℂ)‖

private theorem inverse_pos (M : ℂ ≃L[ℝ] ℂ) : 0 < ‖(M.symm : ℂ →L[ℝ] ℂ)‖ := by
  by_contra! h
  have z : (M.symm : ℂ →L[ℝ] ℂ)=0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have bad := DFunLike.congr_fun z (M 1)
  change M.symm (M 1)=0 at bad
  simp at bad

private theorem ratio (M : ℂ ≃L[ℝ] ℂ) {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    scale M.toContinuousLinearMap u / scale M.toContinuousLinearMap v ≤ condition M := by
  obtain ⟨_,_,up⟩ := scale_bounds M hu
  obtain ⟨vp,low,_⟩ := scale_bounds M hv
  have inv := (inv_le_comm₀ vp (inverse_pos M)).2 low
  rw [div_eq_mul_inv]
  exact mul_le_mul up inv (inv_nonneg.mpr vp.le) (norm_nonneg _)

theorem one_le (M : ℂ ≃L[ℝ] ℂ) : 1≤condition M := by
  simpa only [div_self (scale_bounds M (show ‖(1:ℂ)‖=1 by simp)).1.ne'] using
    (ratio M (show ‖(1:ℂ)‖=1 by simp) (show ‖(1:ℂ)‖=1 by simp))

theorem fourth_close (e t : ℝ) (he : e=1 ∨ e= -1) (ht : 0≤t) :
    ‖(⟨(fourth e t).1,(fourth e t).2⟩ : ℂ) - 1‖ ≤ 2*t := by
  have den : 0<1+t^2 := by positivity
  have normIdentity : ‖(⟨(fourth e t).1,(fourth e t).2⟩ : ℂ) - 1‖^2 =
      4*t^2/(1+t^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    rcases he with rfl | rfl <;> simp [fourth] <;> field_simp <;> ring
  have bound : 4*t^2/(1+t^2)≤4*t^2 := by
    apply (div_le_iff₀ den).2
    nlinarith [sq_nonneg (t^2)]
  nlinarith [norm_nonneg ((⟨(fourth e t).1,(fourth e t).2⟩ : ℂ)-1)]

theorem coefficients (M : ℂ ≃L[ℝ] ℂ) (shape : Shape) {t : ℝ} (ht : 0<t) (small : t≤1/4)
    {a b c d : ℂ} (au : ‖a‖=1) (bu : ‖b‖=1) (cu : ‖c‖=1) (du : ‖d‖=1) (near : ‖a-d‖ ≤ 2*t) :
    let s := scale M.toContinuousLinearMap
    let K := condition M
    |wa shape t*(s a/s d)-1| ≤ 6*K*t ∧
    t/(6*K) ≤ wb t*(s b/s d) ∧ wb t*(s b/s d) ≤ 6*K*t ∧
    t/(6*K) ≤ wc shape t*(s c/s d) ∧ wc shape t*(s c/s d) ≤ 6*K*t := by
  dsimp only
  let K := condition M
  let s := scale M.toContinuousLinearMap
  have hk : 1≤K := one_le M
  have kp : 0<K := by linarith
  obtain ⟨dp,dl,_⟩ := scale_bounds M du
  have iv := (inv_le_comm₀ dp (inverse_pos M)).2 dl
  have nr := ratio_close M.toContinuousLinearMap dp near
  have nr' : |s a/s d-1| ≤ 2*K*t := by
    apply nr.trans
    rw [div_eq_mul_inv]
    calc
      _ ≤ ‖M.toContinuousLinearMap‖*(2*t)*‖M.symm.toContinuousLinearMap‖ :=
        mul_le_mul_of_nonneg_left iv (by positivity)
      _ = _ := by dsimp [K,condition]; ring
  obtain ⟨A,B₁,B₂,C₁,C₂⟩ := coefficient_bounds shape ht small
  have arp : 0≤s a/s d := div_nonneg (scale_bounds M au).1.le dp.le
  have err := mul_le_mul A (ratio M au du) arp (by positivity : 0≤2*t)
  have main : |wa shape t*(s a/s d)-1| ≤ 6*K*t := by
    calc
      _ = |(wa shape t-1)*(s a/s d)+(s a/s d-1)| := by congr 1;ring
      _ ≤ |(wa shape t-1)*(s a/s d)|+|s a/s d-1| := abs_add_le ..
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg arp]; nlinarith only [err,nr',mul_pos ht kp]
  have rest (x : ℝ) (v : ℂ) (hv : ‖v‖=1) (lo : t/2≤x) (hi : x≤2*t) :
      t/(6*K)≤ x*(s v/s d) ∧ x*(s v/s d)≤6*K*t := by
    have vp : 0<s v := (scale_bounds M hv).1
    have u : s v/s d ≤ K := ratio M hv du
    have l := ratio M du hv
    change s d/s v ≤ K at l
    have cross := (div_le_iff₀ vp).1 l
    have lower : K⁻¹ ≤ s v/s d := by
      apply (le_div_iff₀ dp).2
      calc
        K⁻¹*s d ≤ K⁻¹*(K*s v) := mul_le_mul_of_nonneg_left cross (inv_nonneg.mpr kp.le)
        _ = _ := by field_simp
    have lower' := mul_le_mul lo lower (inv_nonneg.mpr kp.le) (by linarith)
    have upper' := mul_le_mul hi u (div_nonneg vp.le dp.le) (by positivity : 0≤2*t)
    constructor
    · apply le_trans _ lower'
      field_simp
      linarith
    · nlinarith only [upper',mul_pos kp ht]
  exact ⟨main,(rest _ b bu B₁ B₂).1,(rest _ b bu B₁ B₂).2,
      (rest _ c cu C₁ C₂).1,(rest _ c cu C₁ C₂).2⟩

end MostLikelyDelaunay.EllipticRanges
