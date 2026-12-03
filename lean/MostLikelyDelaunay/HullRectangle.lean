-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTriangleIntegral

namespace MostLikelyDelaunay.HullRectangle
open MeasureTheory Set IncirclePolynomial HullTriangleMap ContinuousLinearMap

noncomputable def region (R d : ℝ) : Set Point := Icc (-d) (R-d) ×ˢ Icc (-R) R
noncomputable def change (R d : ℝ) (p : Point) : Point := (R*p.1-d,R*(2*p.2-1))
noncomputable def differential (R : ℝ) : Point →L[ℝ] Point :=
  (R • fst ℝ ℝ ℝ).prod ((2*R) • snd ℝ ℝ ℝ)

theorem substitution {R : ℝ} (pos : 0<R) (d : ℝ) (f : Point→ℝ) :
    (∫ z in region R d,f z)=∫ x in square,(2*R^2)*f (change R d x) := by
  have image_eq : change R d '' square=region R d := by
    ext z
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      change ((-d≤R*u-d ∧ R*u-d≤R-d) ∧ (-R≤R*(2*v-1) ∧ R*(2*v-1)≤R))
      rcases hu with ⟨hu0,hu1⟩; rcases hv with ⟨hv0,hv1⟩
      constructor <;> constructor <;> nlinarith only [mul_nonneg pos.le hu0,mul_nonneg pos.le hv0,mul_nonneg pos.le (sub_nonneg.mpr hu1),mul_nonneg pos.le (sub_nonneg.mpr hv1)]
    · rintro ⟨⟨l,u⟩,a,b⟩
      let x:Point := ((z.1+d)/R,(z.2/R+1)/2)
      refine ⟨x,?_,?_⟩
      · constructor
        · exact ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).2 (by linarith)⟩
        · have lo : -1≤z.2/R := (le_div_iff₀ pos).2 (by linarith)
          have hi : z.2/R≤1 := (div_le_one pos).2 b
          exact ⟨by dsimp [x];linarith,by dsimp [x];linarith⟩
      · apply Prod.ext <;> simp [x,change]; all_goals field_simp; all_goals ring
  have inj : InjOn (change R d) square := by
    rintro ⟨u,v⟩ _ ⟨s,t⟩ _ eq
    have X:=congrArg Prod.fst eq
    have Y:=congrArg Prod.snd eq
    simp [change,pos.ne'] at X Y
    congr 1
  have deriv (x : Point) : HasFDerivAt (change R d) (differential R) x := by
    have f:=hasFDerivAt_fst (𝕜:=ℝ) (p:=x)
    have g:=hasFDerivAt_snd (𝕜:=ℝ) (p:=x)
    have a:=((f.const_mul R).sub_const d)
    have b:=(((g.const_mul 2).sub_const 1).const_mul R)
    have both:=a.prodMk b
    unfold change differential
    simpa only [smul_smul,mul_comm R 2] using both
  have det : (differential R).det=2*R^2 := by
    change LinearMap.det ((differential R):Point→ₗ[ℝ]Point)=_
    rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
    simp [differential,LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,smul_eq_mul]
    ring
  let : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have sm : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  have h:=integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Point)
    sm (fun x _=>(deriv x).hasFDerivWithinAt) inj f
  rw [image_eq] at h
  simpa only [det,abs_of_pos (show 0<2*R^2 by positivity),smul_eq_mul] using h

end MostLikelyDelaunay.HullRectangle
