-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.StabilityGeneric

namespace MostLikelyDelaunay.StabilityGeneric
open MeasureTheory Filter IncirclePolynomial StabilityFaces LocalCircumdisk

private theorem avoid_circle (ν : Measure ℂ) (ac : ν≪volume)
    (c o : Point) (r : ℝ) {s : ℝ} (hs : s≠0) : ∀ᵐ z ∂ν,sqdist (point c s z) o≠r := by
  have h : ∀ᵐ p : ℝ×ℝ ∂(volume.prod volume),
      (c.1+s*p.1-o.1)^2+(c.2+s*p.2-o.2)^2≠r := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) measurable_const).compl).2
    filter_upwards with x
    let H := r-(c.1+s*x-o.1)^2
    filter_upwards [volume.ae_ne ((o.2+Real.sqrt H-c.2)/s),volume.ae_ne ((o.2-Real.sqrt H-c.2)/s)] with y up lo
    intro e
    have eq : (c.2+s*y-o.2)^2=H := by dsimp [H];linarith
    have pos : 0≤H := eq ▸ sq_nonneg _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq.trans (Real.sq_sqrt pos).symm) with k|k
    · apply up;apply (eq_div_iff hs).2;linarith
    · apply lo;apply (eq_div_iff hs).2;linarith
  exact ac.ae_le (Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h)

private theorem avoid_fourth (ν : Measure ℂ) (ac : ν≪volume)
    {u v w : Point} (ne : orient u v w≠0) (c : Point) {s : ℝ} (hs : s≠0) :
    ∀ᵐ z ∂ν,incircle u v w (point c s z)≠0 := by
  obtain ⟨b,d⟩:=center_equidistant _ _ _ ne
  filter_upwards [avoid_circle ν ac c (center u v w) (sqdist u (center u v w)) hs] with z away
  rw [circle_power u v w (point c s z) (center u v w) rfl b d]
  exact mul_ne_zero ne (sub_ne_zero.mpr away.symm)

private theorem quadruple (ν : Measure ℂ) [IsProbabilityMeasure ν] (ac : ν≪volume)
    (a b c d : Point) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : Fin 4→ℂ ∂Measure.pi (fun _ => ν),incircle (point a s (w 0)) (point b s (w 1))
      (point c s (w 2)) (point d s (w 3))≠0 := by
  have prod : ∀ᵐ z : ℂ × ℂ × ℂ × ℂ ∂ν.prod (ν.prod (ν.prod ν)),incircle
      (point a s z.1) (point b s z.2.1) (point c s z.2.2.1) (point d s z.2.2.2)≠0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold incircle normSq orient point;fun_prop) measurable_const).compl).2
    filter_upwards with x
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold incircle normSq orient point;fun_prop) measurable_const).compl).2
    filter_upwards [avoid_point ν ac (point a s x) b hs] with y neq
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold incircle normSq orient point;fun_prop) measurable_const).compl).2
    filter_upwards [avoid_line ν ac neq c hs] with z ori
    exact avoid_fourth ν ac ori d hs
  have g := ((MeasurePreserving.id ν).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => ν))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 0)
  have f := ((MeasurePreserving.id ν).prod g).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => ν) 0)
  exact f.quasiMeasurePreserving.ae prod

def NoCocircular (p : Sites L) : Prop := ∀ a b c d,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
  test p a b c d≠0

theorem no_cocircular [Fintype L] (ν : Measure ℂ) [IsProbabilityMeasure ν] (ac : ν≪volume)
    (c : Sites L) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : L→ℂ ∂Measure.pi (fun _ => ν), NoCocircular (fun i => point (c i) s (w i)) := by
  classical
  have single (a b d j : L) : ∀ᵐ w : L→ℂ ∂Measure.pi (fun _ => ν),
      a≠b → a≠d → a≠j → b≠d → b≠j → d≠j → incircle (point (c a) s (w a))
      (point (c b) s (w b)) (point (c d) s (w d)) (point (c j) s (w j))≠0 := by
    by_cases ab : a=b
    · simp [ab]
    by_cases ad : a=d
    · simp [ad]
    by_cases aj : a=j
    · simp [aj]
    by_cases bd : b=d
    · simp [bd]
    by_cases bj : b=j
    · simp [bj]
    by_cases dj : d=j
    · simp [dj]
    let e : Fin 4 → L := ![a,b,d,j]
    have inj : Function.Injective e := by intro i k h;fin_cases i <;> fin_cases k <;> simp_all [e]
    have h:=(SharedCoordinates.reindex_iid ν e inj).quasiMeasurePreserving.ae (quadruple ν ac (c a) (c b) (c d) (c j) hs)
    filter_upwards [h] with w ok;exact fun _ _ _ _ _ _ => ok
  exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (fun d => ae_all_iff.mpr (single a b d))))

end MostLikelyDelaunay.StabilityGeneric
