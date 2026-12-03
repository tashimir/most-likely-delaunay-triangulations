-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.StabilityFaces
import MostLikelyDelaunay.SharedCoordinates
import MostLikelyDelaunay.RadialProjectionDensity

namespace MostLikelyDelaunay.StabilityGeneric
open MeasureTheory Filter IncirclePolynomial StabilityFaces

noncomputable def point (c : Point) (s : ℝ) (z : ℂ) : Point := (c.1+s*z.re,c.2+s*z.im)

private theorem linear_ae (ν : Measure ℂ) (ac : ν≪volume) {A B C : ℝ} (nz : A≠0 ∨ B≠0) :
    ∀ᵐ z ∂ν,A*z.re+B*z.im+C≠0 := by
  have h : ∀ᵐ p : ℝ×ℝ ∂(volume.prod volume),A*p.1+B*p.2+C≠0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) measurable_const).compl).2
    by_cases b : B=0
    · have a := nz.resolve_right (not_ne_iff.mpr b)
      filter_upwards [volume.ae_ne (-C/A)] with x hx
      filter_upwards with y
      intro e;apply hx;apply (eq_div_iff a).2
      rw [b,zero_mul,add_zero] at e;linarith
    · filter_upwards with x
      filter_upwards [volume.ae_ne ((-C-A*x)/B)] with y hy
      intro e;apply hy;apply (eq_div_iff b).2;linarith
  exact ac.ae_le (Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h)

theorem avoid_point (ν : Measure ℂ) (ac : ν≪volume)
    (u c : Point) {s : ℝ} (hs : s≠0) : ∀ᵐ z ∂ν, u≠point c s z := by
  filter_upwards [linear_ae ν ac (C:=c.1-u.1) (Or.inl hs : s≠0 ∨ (0:ℝ)≠0)] with z ne
  intro eq;apply ne; have h : u.1=c.1+s*z.re := congrArg Prod.fst eq
  linarith

theorem avoid_line (ν : Measure ℂ) (ac : ν≪volume)
    {u v : Point} (ne : u≠v) (c : Point) {s : ℝ} (hs : s≠0) : ∀ᵐ z ∂ν,orient u v (point c s z)≠0 := by
  have nz : -(v.2-u.2)*s≠0 ∨ (v.1-u.1)*s≠0 := by
    rcases ne_or_eq (v.2-u.2) 0 with n|e
    · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr n) hs)
    · exact Or.inr (mul_ne_zero (fun e' => ne (Prod.ext (sub_eq_zero.mp e').symm (sub_eq_zero.mp e).symm)) hs)
  filter_upwards [linear_ae ν ac (C:=orient u v c) nz] with z n
  intro e;apply n
  unfold orient point at *;dsimp at e;linear_combination e

private theorem triangle (ν : Measure ℂ) [IsProbabilityMeasure ν] (ac : ν≪volume)
    (a b c : Point) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : Fin 3→ℂ ∂Measure.pi (fun _ => ν),orient (point a s (w 0)) (point b s (w 1)) (point c s (w 2))≠0 := by
  have prod : ∀ᵐ z : ℂ × ℂ × ℂ ∂ν.prod (ν.prod ν),
      orient (point a s z.1) (point b s z.2.1) (point c s z.2.2)≠0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold orient point;fun_prop) measurable_const).compl).2
    filter_upwards with x
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold orient point;fun_prop) measurable_const).compl).2
    filter_upwards [avoid_point ν ac (point a s x) b hs] with y neq
    exact avoid_line ν ac neq c hs
  have f := ((MeasurePreserving.id ν).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => ν))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 0)
  exact f.quasiMeasurePreserving.ae prod

theorem no_collinear [Fintype L] (ν : Measure ℂ) [IsProbabilityMeasure ν] (ac : ν≪volume)
    (c : Sites L) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : L→ℂ ∂Measure.pi (fun _ => ν), NoCollinear (fun i => point (c i) s (w i)) := by
  classical
  have single (a b d : L) : ∀ᵐ w : L→ℂ ∂Measure.pi (fun _ => ν),
      a≠b → a≠d → b≠d → orient (point (c a) s (w a)) (point (c b) s (w b)) (point (c d) s (w d))≠0 := by
    by_cases ab : a=b
    · simp [ab]
    by_cases ad : a=d
    · simp [ad]
    by_cases bd : b=d
    · simp [bd]
    let e : Fin 3 → L := ![a,b,d]
    have inj : Function.Injective e := by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [e]
    have h:=(SharedCoordinates.reindex_iid ν e inj).quasiMeasurePreserving.ae (triangle ν ac (c a) (c b) (c d) hs)
    filter_upwards [h] with w ok;exact fun _ _ _ => ok
  exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (single a b)))

end MostLikelyDelaunay.StabilityGeneric
