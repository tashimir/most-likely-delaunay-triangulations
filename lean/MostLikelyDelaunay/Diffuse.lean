-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.Elliptic
import MostLikelyDelaunay.StabilityCocircular

namespace MostLikelyDelaunay.Diffuse
open MeasureTheory IncirclePolynomial StabilityGeneric StabilityFaces LocalCircumdisk
open Strip

private theorem projection_eq (z u : ℂ) : inner ℝ u z=u.re*z.re+u.im*z.im := by
  change z.re*u.re-z.im*(-u.im)=_
  ring

private theorem projection_ne (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ}
    (strip : BoundedStrips ν G) (u : ℂ) (unit : ‖u‖=1) (a : ℝ) :
    ∀ᵐ z ∂ν, inner ℝ u z ≠ a := by
  have zero := strip u unit a a le_rfl
  rw [sub_self,mul_zero,Set.Icc_self] at zero
  have h := le_antisymm zero measureReal_nonneg
  rw [ae_iff]
  simp only [ne_eq,not_not]
  change ν ((fun z => inner ℝ u z) ⁻¹' {a})=0
  simpa only [measureReal_def,ENNReal.toReal_eq_zero_iff,measure_ne_top,or_false] using h

private theorem linear (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (strip : BoundedStrips ν G)
    (A B C : ℝ) (nonzero : A≠0 ∨ B≠0) : ∀ᵐ z ∂ν,A*z.re+B*z.im+C≠0 := by
  let u : ℂ := ⟨A,B⟩
  have u0 : u≠0 := by
    intro h
    rcases nonzero with a|b
    · exact a (congrArg Complex.re h)
    · exact b (congrArg Complex.im h)
  have pos := norm_pos_iff.mpr u0
  let v := ‖u‖⁻¹ • u
  have unit : ‖v‖=1 := by
    change ‖(‖u‖⁻¹ : ℝ) • u‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  filter_upwards [projection_ne ν strip v unit (-C/‖u‖)] with z hz
  intro bad
  apply hz
  rw [real_inner_smul_left,projection_eq]
  change ‖u‖⁻¹*(A*z.re+B*z.im)= -C/‖u‖
  rw [show A*z.re+B*z.im = -C by linarith,div_eq_mul_inv,mul_comm]

private theorem point_ne (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (strip : BoundedStrips ν G)
    (u c : Point) {s : ℝ} (hs : s≠0) : ∀ᵐ z ∂ν, u≠point c s z := by
  filter_upwards [linear ν strip s 0 (c.1-u.1) (Or.inl hs)] with z ok
  intro eq
  have h : u.1=c.1+s*z.re := congrArg Prod.fst eq
  exact ok (by linarith)

private theorem line_ne (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (strip : BoundedStrips ν G)
    {u v : Point} (ne : u≠v) (c : Point) {s : ℝ} (hs : s≠0) : ∀ᵐ z ∂ν,orient u v (point c s z)≠0 := by
  have nz : -(v.2-u.2)*s≠0 ∨ (v.1-u.1)*s≠0 := by
    rcases ne_or_eq (v.2-u.2) 0 with n|e
    · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr n) hs)
    · exact Or.inr (mul_ne_zero (fun e' => ne (Prod.ext (sub_eq_zero.mp e').symm (sub_eq_zero.mp e).symm)) hs)
  filter_upwards [linear ν strip _ _ (orient u v c) nz] with z n
  intro e;apply n
  unfold orient point at *; dsimp at e; linear_combination e

private theorem circle_ne (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (g : 0≤G) (strip : BoundedStrips ν G)
    (c o : Point) (r : ℝ) {s : ℝ} (hs : s≠0) : ∀ᵐ z ∂ν,sqdist (point c s z) o≠r := by
  let v : ℂ := ⟨(o.1-c.1)/s,(o.2-c.2)/s⟩
  let R := Real.sqrt (r/s^2)
  have z0 := circle_zero ν g strip v R
  have hn : ∀ᵐ z ∂ν,‖z-v‖≠R := by simpa only [ae_iff,ne_eq,not_not] using z0
  filter_upwards [hn] with z hz
  intro bad
  apply hz
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by
    rw [←bad]
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (norm_nonneg _)).2
  symm
  rw [Complex.sq_norm]
  change (z.re-(o.1-c.1)/s)*(z.re-(o.1-c.1)/s)+(z.im-(o.2-c.2)/s)*(z.im-(o.2-c.2)/s)=r/s^2
  rw [←bad]
  unfold sqdist point normSq
  simp only [Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

private theorem triangle (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (strip : BoundedStrips ν G)
    (a b c : Point) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : Fin 3→ℂ ∂Measure.pi (fun _ => ν),orient (point a s (w 0)) (point b s (w 1)) (point c s (w 2))≠0 := by
  have prod : ∀ᵐ z : ℂ × ℂ × ℂ ∂ν.prod (ν.prod ν),
      orient (point a s z.1) (point b s z.2.1) (point c s z.2.2)≠0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold orient point;fun_prop) measurable_const).compl).2
    filter_upwards with x
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold orient point;fun_prop) measurable_const).compl).2
    filter_upwards [point_ne ν strip (point a s x) b hs] with y neq
    exact line_ne ν strip neq c hs
  have f := ((MeasurePreserving.id ν).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => ν))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 0)
  exact f.quasiMeasurePreserving.ae prod

theorem no_collinear [Fintype L] (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (strip : BoundedStrips ν G)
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
    have h:=(SharedCoordinates.reindex_iid ν e inj).quasiMeasurePreserving.ae (triangle ν strip (c a) (c b) (c d) hs)
    filter_upwards [h] with w ok;exact fun _ _ _ => ok
  exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (single a b)))

private theorem avoid_fourth (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (g : 0≤G) (strip : BoundedStrips ν G)
    {u v w : Point} (ne : orient u v w≠0) (c : Point) {s : ℝ} (hs : s≠0) :
    ∀ᵐ z ∂ν,incircle u v w (point c s z)≠0 := by
  obtain ⟨b,d⟩:=center_equidistant _ _ _ ne
  filter_upwards [circle_ne ν g strip c (center u v w) (sqdist u (center u v w)) hs] with z away
  rw [circle_power u v w (point c s z) (center u v w) rfl b d]
  exact mul_ne_zero ne (sub_ne_zero.mpr away.symm)

private theorem quadruple (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (g : 0≤G) (strip : BoundedStrips ν G)
    (a b c d : Point) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : Fin 4→ℂ ∂Measure.pi (fun _ => ν),incircle (point a s (w 0)) (point b s (w 1))
      (point c s (w 2)) (point d s (w 3))≠0 := by
  have prod : ∀ᵐ z : ℂ × ℂ × ℂ × ℂ ∂ν.prod (ν.prod (ν.prod ν)),incircle
      (point a s z.1) (point b s z.2.1) (point c s z.2.2.1) (point d s z.2.2.2)≠0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold incircle normSq orient point;fun_prop) measurable_const).compl).2
    filter_upwards with x
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold incircle normSq orient point;fun_prop) measurable_const).compl).2
    filter_upwards [point_ne ν strip (point a s x) b hs] with y neq
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by unfold incircle normSq orient point;fun_prop) measurable_const).compl).2
    filter_upwards [line_ne ν strip neq c hs] with z ori
    exact avoid_fourth ν g strip ori d hs
  have g := ((MeasurePreserving.id ν).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => ν))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 0)
  have f := ((MeasurePreserving.id ν).prod g).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => ν) 0)
  exact f.quasiMeasurePreserving.ae prod

theorem no_cocircular [Fintype L] (ν : Measure ℂ) [IsProbabilityMeasure ν] {G : ℝ} (g : 0≤G) (strip : BoundedStrips ν G)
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
    have h:=(SharedCoordinates.reindex_iid ν e inj).quasiMeasurePreserving.ae (quadruple ν g strip (c a) (c b) (c d) (c j) hs)
    filter_upwards [h] with w ok;exact fun _ _ _ _ _ _ => ok
  exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (fun d => ae_all_iff.mpr (single a b d))))

theorem general_position [Fintype L] (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    (M : ℂ ≃L[ℝ] ℂ) (common : ∀ u : ℂ, ‖u‖=1 → ν.map (fun z => inner ℝ u z)=μ)
    {G : ℝ} (hG : 0≤G) (dom : μ ≤ ENNReal.ofReal G • volume)
    (c : Sites L) {s : ℝ} (hs : s≠0) :
    ∀ᵐ w : L→ℂ ∂Measure.pi (fun _ => ν.map M),
      NoCollinear (fun i => point (c i) s (w i)) ∧ NoCocircular (fun i => point (c i) s (w i)) := by
  let : IsProbabilityMeasure (ν.map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).2 inferInstance
  have strips := Elliptic.strip_bound ν μ M common hG dom
  filter_upwards [no_collinear _ strips c hs,
    no_cocircular _ (mul_nonneg hG (norm_nonneg _)) strips c hs] with w h₁ h₂
  exact ⟨h₁,h₂⟩

end MostLikelyDelaunay.Diffuse
