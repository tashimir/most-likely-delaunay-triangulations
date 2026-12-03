-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.GeometryNeighborhood
import MostLikelyDelaunay.Reduction
import MostLikelyDelaunay.PlanarGaussian
import MostLikelyDelaunay.LawsDisk

namespace MostLikelyDelaunay.Stability
open MeasureTheory ProbabilityTheory Filter Set IncirclePolynomial StabilityFaces
  StabilityGeneric TypeClassifier
open scoped Topology ENNReal

noncomputable section

def shift {n : ℕ} (c : Sites (Fin n)) (x : Fin n → ℂ) : Sites (Fin n) :=
  fun i => ((c i).1 + (x i).re, (c i).2 + (x i).im)

abbrev type {n : ℕ} (p : Sites (Fin n)) : Reduction.Faces n :=
  LocalFaces.labelledTriangles p Finset.univ

def Generic {n : ℕ} (c : Sites (Fin n)) : Prop := NoCollinear c ∧ NoCocircular c

def Tolerance {n : ℕ} (c : Sites (Fin n)) (r : ℝ) : Prop :=
  ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ < r) → classify (shift c x) = classify c

theorem classify_generic {n : ℕ} {c : Sites (Fin n)} (g : Generic c) :
    classify c = some (type c) := by
  rw [geometric]
  simp only [show NoCollinear c ∧ NoCocircular c from g, and_self, ↓reduceIte]

theorem of_classify {n : ℕ} {c q : Sites (Fin n)} (g : Generic c) (h : classify q = classify c) :
    Generic q ∧ type q = type c := by
  rw [classify_generic g, geometric] at h
  by_cases gq : NoCollinear q ∧ NoCocircular q
  · simp only [gq, and_self, ↓reduceIte, Option.some.injEq] at h
    exact ⟨gq, h⟩
  · simp [gq] at h

theorem dist_shift_le {n : ℕ} (c : Sites (Fin n)) (x : Fin n → ℂ) (i : Fin n) :
    dist (shift c x i) (c i) ≤ ‖x i‖ := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [shift, add_sub_cancel_left]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem tolerance_sites {n : ℕ} {c : Sites (Fin n)} (g : Generic c) :
    ∃ r > 0, ∀ q : Sites (Fin n), (∀ i, dist (q i) (c i) < r) → classify q = classify c := by
  obtain ⟨r, rp, h⟩ := Metric.eventually_nhds_iff.mp (GeometryNeighborhood.neighborhood c g.1 g.2)
  exact ⟨r, rp, fun q hq => h ((dist_pi_lt_iff rp).mpr hq)⟩

theorem tolerance {n : ℕ} {c : Sites (Fin n)} (g : Generic c) : ∃ r > 0, Tolerance c r := by
  obtain ⟨r, rp, h⟩ := tolerance_sites g
  exact ⟨r, rp, fun x hx => h _ fun i => (dist_shift_le c x i).trans_lt (hx i)⟩

theorem Tolerance.generic_type {n : ℕ} {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r)
    {x : Fin n → ℂ} (hx : ∀ i, ‖x i‖ < r) : Generic (shift c x) ∧ type (shift c x) = type c :=
  of_classify g (t x hx)

theorem stability_radius {n : ℕ} {c : Sites (Fin n)} (g : Generic c) :
    ∃ r > 0, ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ < r) →
      Generic (shift c x) ∧ type (shift c x) = type c := by
  obtain ⟨r, rp, t⟩ := tolerance g
  exact ⟨r, rp, fun _ hx => t.generic_type g hx⟩

def outside {n : ℕ} (r : ℝ) : Set (Fin n → ℂ) := {x | ∃ i, r ≤ ‖x i‖}

theorem measurable_outside {n : ℕ} (r : ℝ) : MeasurableSet (outside (n := n) r) := by
  have e : outside (n := n) r = ⋃ i, Function.eval i ⁻¹' {z : ℂ | r ≤ ‖z‖} := by
    ext x; simp [outside]
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_le measurable_const measurable_norm).preimage (measurable_pi_apply i)

theorem inside_subset {n : ℕ} {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r) :
    (outside r)ᶜ ⊆ {x | type (shift c x) = type c} := by
  intro x hx
  simp only [outside, mem_compl_iff, mem_ofPred_eq, not_exists, not_le] at hx
  exact (t.generic_type g hx).2

theorem other_subset {n : ℕ} {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r)
    {T : Reduction.Faces n} (ne : T ≠ type c) :
    {x | type (shift c x) = T} ⊆ outside r := by
  intro x hx
  by_contra h
  exact ne (hx.symm.trans (inside_subset g t h))

theorem centre_lower {n : ℕ} (P : Measure (Fin n → ℂ)) [IsProbabilityMeasure P]
    {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r) :
    1 - P.real (outside r) ≤ P.real {x | type (shift c x) = type c} := by
  rw [← probReal_compl_eq_one_sub (measurable_outside r)]
  exact measureReal_mono (inside_subset g t)

theorem other_upper {n : ℕ} (P : Measure (Fin n → ℂ)) [IsFiniteMeasure P]
    {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r)
    {T : Reduction.Faces n} (ne : T ≠ type c) :
    P.real {x | type (shift c x) = T} ≤ P.real (outside r) :=
  measureReal_mono (other_subset g t ne)

theorem unique_mode {n : ℕ} (P : Measure (Fin n → ℂ)) [IsProbabilityMeasure P]
    {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r) (small : P.real (outside r) < 1/2) :
    UnitScale.IsMode P (fun x => type (shift c x)) (type c) ∧
    ∀ T, T ≠ type c → P.real ((fun x => type (shift c x)) ⁻¹' {T}) <
      P.real ((fun x => type (shift c x)) ⁻¹' {type c}) := by
  have low := centre_lower P g t
  have strict : ∀ T, T ≠ type c → P.real ((fun x => type (shift c x)) ⁻¹' {T}) <
      P.real ((fun x => type (shift c x)) ⁻¹' {type c}) := fun T ne => by
    have up := other_upper P g t ne
    change P.real {x | type (shift c x) = T} < P.real {x | type (shift c x) = type c}
    linarith
  refine ⟨fun u => ?_, strict⟩
  by_cases e : u = type c
  · rw [e]
  · exact (strict u e).le

theorem mode_eq {n : ℕ} (P : Measure (Fin n → ℂ)) [IsProbabilityMeasure P]
    {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r) (small : P.real (outside r) < 1/2)
    {T : Reduction.Faces n} (m : UnitScale.IsMode P (fun x => type (shift c x)) T) :
    T = type c := by
  by_contra ne
  exact absurd (m (type c)) (not_le.mpr ((unique_mode P g t small).2 T ne))

theorem outside_iid {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (r : ℝ) :
    (Measure.pi fun _ : Fin n => ν).real (outside r) ≤ n * ν.real {z | r ≤ ‖z‖} := by
  have e : outside (n := n) r = ⋃ i, Function.eval i ⁻¹' {z : ℂ | r ≤ ‖z‖} := by
    ext x; simp [outside]
  rw [e]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  simp_rw [(measurePreserving_eval (fun _ : Fin n => ν) _).measureReal_preimage
    (measurableSet_le measurable_const measurable_norm).nullMeasurableSet]
  simp

theorem outside_iid_null {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] {b r : ℝ}
    (bound : ν {z | b < ‖z‖} = 0) (lt : b < r) :
    (Measure.pi fun _ : Fin n => ν) (outside r) = 0 := by
  have e : outside (n := n) r = ⋃ i, Function.eval i ⁻¹' {z : ℂ | r ≤ ‖z‖} := by
    ext x; simp [outside]
  rw [e]
  refine measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ ?_
  exact measure_mono_null (fun z (hz : r ≤ ‖z‖) => (lt.trans_le hz : b < ‖z‖)) bound

theorem bounded_noise {n : ℕ} {c : Sites (Fin n)} {r : ℝ} (g : Generic c) (t : Tolerance c r)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] {b : ℝ} (bound : ν {z | b < ‖z‖} = 0) (lt : b < r) :
    (∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), type (shift c x) = type c) ∧
    (Measure.pi fun _ : Fin n => ν).real {x | type (shift c x) = type c} = 1 ∧
    ∀ T, T ≠ type c → (Measure.pi fun _ : Fin n => ν).real {x | type (shift c x) = T} = 0 := by
  have null := outside_iid_null (n := n) ν bound lt
  have ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), type (shift c x) = type c :=
    measure_mono_null (fun x hx => by
      by_contra h
      exact hx (inside_subset g t h)) null
  refine ⟨ae, ?_, fun T ne => ?_⟩
  · have := centre_lower (Measure.pi fun _ : Fin n => ν) g t
    rw [measureReal_def, null, ENNReal.toReal_zero] at this
    exact le_antisymm measureReal_le_one (by linarith)
  · have := other_upper (Measure.pi fun _ : Fin n => ν) g t ne
    rw [measureReal_def (s := outside r), null, ENNReal.toReal_zero] at this
    exact le_antisymm this measureReal_nonneg

theorem bounded_modal {n : ℕ} (y : Fin n → GridCurves.Point)
    (g : Generic (fun i => GridCurves.realPoint (y i))) :
    ∃ r > 0, ∀ (ν : Measure ℂ) [IsProbabilityMeasure ν] (b : ℝ), ν {z | b < ‖z‖} = 0 → b < r →
      Reduction.Modal ν y (type fun i => GridCurves.realPoint (y i)) ∧
      ∀ T, Reduction.Modal ν y T → T = type fun i => GridCurves.realPoint (y i) := by
  obtain ⟨r, rp, t⟩ := tolerance g
  refine ⟨r, rp, fun ν _ b bound lt => ?_⟩
  have null := outside_iid_null (n := n) ν bound lt
  have small : (Measure.pi fun _ : Fin n => ν).real (outside r) < 1/2 := by
    rw [measureReal_def, null]; norm_num
  exact ⟨(unique_mode _ g t small).1, fun T m => mode_eq _ g t small m⟩

theorem tail_tendsto (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    Tendsto (fun R : ℝ => ν.real {z | R ≤ ‖z‖}) atTop (𝓝 0) := by
  have anti : Antitone (fun R : ℝ => {z : ℂ | R ≤ ‖z‖}) := fun a b h z hz => le_trans h hz
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun R => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : (⋂ R : ℝ, {z : ℂ | R ≤ ‖z‖}) = ∅ := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨‖z‖ + 1, by linarith⟩
  rw [empty, measure_empty] at lim
  simpa [Function.comp_def, measureReal_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

theorem point_shift {n : ℕ} (c : Sites (Fin n)) (σ : ℝ) (x : Fin n → ℂ) :
    (fun i => point (c i) σ (x i)) = shift c (fun i => (σ : ℂ) * x i) := by
  funext i
  simp [point, shift]

theorem scaled_outside {n : ℕ} {r σ : ℝ} (hσ : 0 < σ) :
    (fun x : Fin n → ℂ => fun i => (σ : ℂ) * x i) ⁻¹' outside r = outside (r / σ) := by
  ext x
  simp only [outside, mem_preimage, mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hσ, div_le_iff₀ hσ, mul_comm σ]

theorem scaled_lower {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] {c : Sites (Fin n)} {r : ℝ}
    (g : Generic c) (t : Tolerance c r) {σ : ℝ} (hσ : 0 < σ) :
    1 - n * ν.real {z | r / σ ≤ ‖z‖} ≤
      (Measure.pi fun _ : Fin n => ν).real {x | type (fun i => point (c i) σ (x i)) = type c} := by
  have sub : (outside (n := n) (r / σ))ᶜ ⊆ {x | type (fun i => point (c i) σ (x i)) = type c} := by
    intro x hx
    rw [mem_ofPred_eq, point_shift]
    rw [← scaled_outside hσ] at hx
    exact inside_subset g t hx
  have := outside_iid (n := n) ν (r / σ)
  have m := measureReal_mono (μ := Measure.pi fun _ : Fin n => ν) sub
  rw [probReal_compl_eq_one_sub (measurable_outside _)] at m
  linarith

theorem scaled_other {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] {c : Sites (Fin n)} {r : ℝ}
    (g : Generic c) (t : Tolerance c r) {σ : ℝ} (hσ : 0 < σ) {T : Reduction.Faces n}
    (ne : T ≠ type c) :
    (Measure.pi fun _ : Fin n => ν).real {x | type (fun i => point (c i) σ (x i)) = T} ≤
      n * ν.real {z | r / σ ≤ ‖z‖} := by
  have sub : {x | type (fun i => point (c i) σ (x i)) = T} ⊆ outside (n := n) (r / σ) := by
    intro x hx
    rw [mem_ofPred_eq, point_shift] at hx
    rw [← scaled_outside hσ]
    exact other_subset g t ne hx
  exact (measureReal_mono sub).trans (outside_iid ν _)

theorem scaled_tail {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] {r : ℝ} (rp : 0 < r) :
    Tendsto (fun σ : ℝ => (n : ℝ) * ν.real {z | r / σ ≤ ‖z‖}) (𝓝[>] 0) (𝓝 0) := by
  have big : Tendsto (fun σ : ℝ => r / σ) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop rp
  simpa using ((tail_tendsto ν).comp big).const_mul (n : ℝ)

theorem small_noise {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] {c : Sites (Fin n)}
    (g : Generic c) :
    Tendsto (fun σ : ℝ => (Measure.pi fun _ : Fin n => ν).real
      {x | type (fun i => point (c i) σ (x i)) = type c}) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨r, rp, t⟩ := tolerance g
  have low : Tendsto (fun σ : ℝ => 1 - (n : ℝ) * ν.real {z | r / σ ≤ ‖z‖}) (𝓝[>] 0) (𝓝 1) := by
    simpa using (scaled_tail (n := n) ν rp).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact scaled_lower ν g t hσ

theorem small_noise_mode {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] {c : Sites (Fin n)}
    (g : Generic c) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      UnitScale.IsMode (Measure.pi fun _ : Fin n => ν)
        (fun x => type (fun i => point (c i) σ (x i))) (type c) ∧
      ∀ T, T ≠ type c →
        (Measure.pi fun _ : Fin n => ν).real {x | type (fun i => point (c i) σ (x i)) = T} <
        (Measure.pi fun _ : Fin n => ν).real {x | type (fun i => point (c i) σ (x i)) = type c} := by
  obtain ⟨r, rp, t⟩ := tolerance g
  filter_upwards [self_mem_nhdsWithin, (scaled_tail (n := n) ν rp).eventually (gt_mem_nhds
    (show (0 : ℝ) < 1/2 by norm_num))] with σ hσ small
  have low := scaled_lower ν g t hσ
  have strict : ∀ T, T ≠ type c →
      (Measure.pi fun _ : Fin n => ν).real {x | type (fun i => point (c i) σ (x i)) = T} <
      (Measure.pi fun _ : Fin n => ν).real {x | type (fun i => point (c i) σ (x i)) = type c} :=
    fun T ne => by
      have up := scaled_other ν g t hσ ne
      linarith
  refine ⟨fun u => ?_, strict⟩
  by_cases e : u = type c
  · rw [e]
  · exact (strict u e).le

theorem gaussian_small_noise {n : ℕ} {c : Sites (Fin n)} (g : Generic c) :
    Tendsto (fun σ : ℝ => (Measure.pi fun _ : Fin n => PlanarGaussian.law).real
      {x | type (fun i => point (c i) σ (x i)) = type c}) (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      UnitScale.IsMode (Measure.pi fun _ : Fin n => PlanarGaussian.law)
        (fun x => type (fun i => point (c i) σ (x i))) (type c) ∧
      ∀ T, T ≠ type c →
        (Measure.pi fun _ : Fin n => PlanarGaussian.law).real
          {x | type (fun i => point (c i) σ (x i)) = T} <
        (Measure.pi fun _ : Fin n => PlanarGaussian.law).real
          {x | type (fun i => point (c i) σ (x i)) = type c} :=
  ⟨small_noise _ g, small_noise_mode _ g⟩

theorem Tolerance.scale {n : ℕ} {c : Sites (Fin n)} {r : ℝ} (t : Tolerance c r) {k : ℝ} (hk : 0 < k) :
    Tolerance (fun i => k • c i) (k * r) := by
  have frame (p : Sites (Fin n)) :
      classify (fun i => (k * (p i).1 + 0, k * (p i).2 + 0)) = classify p :=
    GaussianFourEvent.classifier_frame p hk.ne' (0, 0)
  intro x hx
  have small : ∀ i, ‖(k⁻¹ : ℂ) * x i‖ < r := fun i => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, inv_mul_lt_iff₀ hk]
    exact hx i
  have e1 : shift (fun i => k • c i) x =
      fun i => (k * (shift c (fun i => (k⁻¹ : ℂ) * x i) i).1 + 0,
        k * (shift c (fun i => (k⁻¹ : ℂ) * x i) i).2 + 0) := by
    funext i
    apply Prod.ext <;> simp [shift] <;> field_simp
  have e2 : (fun i => k • c i) = fun i => (k * (c i).1 + 0, k * (c i).2 + 0) := by
    funext i; apply Prod.ext <;> simp
  rw [e1, e2, frame, frame]
  exact t _ small

theorem scale_generic {n : ℕ} {c : Sites (Fin n)} (g : Generic c) {k : ℝ} (hk : 0 < k) :
    Generic (fun i => k • c i) ∧ type (fun i => k • c i) = type c := by
  apply of_classify g
  have e2 : (fun i => k • c i) = fun i => (k * (c i).1 + 0, k * (c i).2 + 0) := by
    funext i; apply Prod.ext <;> simp
  rw [e2]
  exact GaussianFourEvent.classifier_frame c hk.ne' (0, 0)

theorem stable_regime {n : ℕ} {c : Sites (Fin n)} (g : Generic c) :
    ∃ r > 0, ∀ (ν : Measure ℂ) [IsProbabilityMeasure ν] (b : ℝ), ν {z | b < ‖z‖} = 0 →
      ∀ k : ℝ, 0 < k → b < k * r →
        (∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), type (shift (fun i => k • c i) x) = type c) ∧
        (Measure.pi fun _ : Fin n => ν).real {x | type (shift (fun i => k • c i) x) = type c} = 1 ∧
        UnitScale.IsMode (Measure.pi fun _ : Fin n => ν)
          (fun x => type (shift (fun i => k • c i) x)) (type c) ∧
        ∀ T, UnitScale.IsMode (Measure.pi fun _ : Fin n => ν)
          (fun x => type (shift (fun i => k • c i) x)) T → T = type c := by
  obtain ⟨r, rp, t⟩ := tolerance g
  refine ⟨r, rp, fun ν _ b bound k hk lt => ?_⟩
  obtain ⟨gk, ek⟩ := scale_generic g hk
  have tk := t.scale hk
  obtain ⟨ae, one, _⟩ := bounded_noise gk tk ν bound lt
  have null := outside_iid_null (n := n) ν bound lt
  have small : (Measure.pi fun _ : Fin n => ν).real (outside (k * r)) < 1/2 := by
    rw [measureReal_def, null]; norm_num
  rw [ek] at ae one
  refine ⟨ae, one, ?_, fun T m => ?_⟩
  · simpa [ek] using (unique_mode _ gk tk small).1
  · rw [← ek]; exact mode_eq _ gk tk small m

theorem uniformDisk_stable {n : ℕ} {c : Sites (Fin n)} (g : Generic c) :
    ∃ r > 0, ∀ s : ℝ, 0 < s → ∀ k : ℝ, 0 < k → s < k * r →
      (Measure.pi fun _ : Fin n => LawsDisk.uniformDisk s).real
        {x | type (shift (fun i => k • c i) x) = type c} = 1 ∧
      ∀ T, UnitScale.IsMode (Measure.pi fun _ : Fin n => LawsDisk.uniformDisk s)
        (fun x => type (shift (fun i => k • c i) x)) T ↔ T = type c := by
  obtain ⟨r, rp, h⟩ := stable_regime g
  refine ⟨r, rp, fun s hs k hk lt => ?_⟩
  have := LawsDisk.uniformDisk_isProbability hs
  obtain ⟨_, one, mode, uniq⟩ := h (LawsDisk.uniformDisk s) s
    (LawsDisk.uniformDisk_outside s) k hk lt
  exact ⟨one, fun T => ⟨uniq T, fun e => e ▸ mode⟩⟩

end

end MostLikelyDelaunay.Stability
