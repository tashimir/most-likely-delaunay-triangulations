-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.Strip
import MostLikelyDelaunay.NegativeScalar
import MostLikelyDelaunay.IncirclePolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.NegativePlanar

open MostLikelyDelaunay

theorem inner_eq (u z : ℂ) : inner ℝ u z = u.re * z.re + u.im * z.im := by
  simp [Complex.inner, Complex.mul_re]; ring

theorem common_symmetric (ν : Measure ℂ) (μ : Measure ℝ)
    (h : ∀ u : ℂ, ‖u‖ = 1 → ν.map (fun z => inner ℝ u z) = μ) :
    MeasurePreserving (fun x : ℝ => -x) μ μ := by
  refine ⟨measurable_neg, ?_⟩
  have m1 : Measurable (fun z : ℂ => inner ℝ (1:ℂ) z) := (continuous_const.inner continuous_id).measurable
  have e : (fun z : ℂ => inner ℝ (-1:ℂ) z) = (fun x : ℝ => -x) ∘ (fun z : ℂ => inner ℝ (1:ℂ) z) := by
    funext z; simp [inner_neg_left]
  calc μ.map (fun x => -x) = (ν.map (fun z => inner ℝ (1:ℂ) z)).map (fun x => -x) := by rw [h 1 (by simp)]
    _ = ν.map (fun z => inner ℝ (-1:ℂ) z) := by rw [Measure.map_map measurable_neg m1, e]
    _ = μ := h (-1) (by simp)

theorem scaled_symmetric (ν : Measure ℂ) (μ : Measure ℝ) (s : ℂ → ℝ)
    (pos : ∀ u : ℂ, ‖u‖ = 1 → 0 < s u) (even : ∀ u : ℂ, s (-u) = s u)
    (h : ∀ u : ℂ, ‖u‖ = 1 → ν.map (fun z => inner ℝ u z) = μ.map (fun x => s u * x)) :
    MeasurePreserving (fun x : ℝ => -x) μ μ := by
  refine ⟨measurable_neg, ?_⟩
  have m1 : Measurable (fun z : ℂ => inner ℝ (1:ℂ) z) := (continuous_const.inner continuous_id).measurable
  set r := s 1
  have hr : 0 < r := pos 1 (by simp)
  have mr : Measurable (fun x : ℝ => r * x) := measurable_const_mul r
  have mi : Measurable (fun x : ℝ => r⁻¹ * x) := measurable_const_mul r⁻¹
  have e : (fun z : ℂ => inner ℝ (-1:ℂ) z) = (fun x : ℝ => -x) ∘ (fun z : ℂ => inner ℝ (1:ℂ) z) := by
    funext z; simp [inner_neg_left]
  have key : (μ.map (fun x => r * x)).map (fun x => -x) = μ.map (fun x => r * x) := by
    calc (μ.map (fun x => r * x)).map (fun x => -x)
        = (ν.map (fun z => inner ℝ (1:ℂ) z)).map (fun x => -x) := by rw [h 1 (by simp)]
      _ = ν.map (fun z => inner ℝ (-1:ℂ) z) := by rw [Measure.map_map measurable_neg m1, e]
      _ = μ.map (fun x => s (-1) * x) := h (-1) (by simp)
      _ = μ.map (fun x => r * x) := by rw [even]
  have back := congrArg (fun η : Measure ℝ => η.map (fun x => r⁻¹ * x)) key
  rw [Measure.map_map mi measurable_neg, Measure.map_map (mi.comp measurable_neg) mr,
    Measure.map_map mi mr] at back
  have f1 : (((fun x : ℝ => r⁻¹ * x) ∘ Neg.neg) ∘ fun x => r * x) = fun x => -x := by
    funext x; simp only [Function.comp]; field_simp
  have f2 : (fun x : ℝ => r⁻¹ * x) ∘ (fun x => r * x) = id := by
    funext x; simp only [Function.comp, id]; field_simp
  rw [f1, f2, Measure.map_id] at back
  exact back

theorem slice_le {μ : Measure ℝ} {G : ℝ} (hG : 0 ≤ G) (dens : μ ≤ ENNReal.ofReal G • volume)
    {α : ℝ} (hα : α ≠ 0) (c a b : ℝ) :
    μ {x | α * x + c ∈ Icc a b} ≤ ENNReal.ofReal (G * (b - a) / |α|) := by
  have hs : {x : ℝ | α * x + c ∈ Icc a b} = (fun x => α * x) ⁻¹' Icc (a - c) (b - c) := by
    ext x; simp only [mem_preimage, mem_Icc]; change a ≤ α * x + c ∧ α * x + c ≤ b ↔ _; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  calc μ {x | α * x + c ∈ Icc a b} ≤ (ENNReal.ofReal G • volume) {x | α * x + c ∈ Icc a b} := dens _
    _ = ENNReal.ofReal G * (ENNReal.ofReal |α⁻¹| * ENNReal.ofReal (b - a)) := by
        rw [Measure.smul_apply, smul_eq_mul, hs, Real.volume_preimage_mul_left hα, Real.volume_Icc,
          show b - c - (a - c) = b - a by ring]
    _ = ENNReal.ofReal (G * (b - a) / |α|) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hG, abs_inv]
        congr 1
        field_simp

noncomputable def lawX : Measure ℝ := ENNReal.ofReal (1/2) • volume.restrict (Icc (-1) 1)
noncomputable def lawY : Measure ℝ := ENNReal.ofReal (1/2) • volume.restrict (Icc (-2) (-1) ∪ Icc 1 2)

theorem lawX_apply (s : Set ℝ) : lawX s = ENNReal.ofReal (1/2) * volume (s ∩ Icc (-1) 1) := by
  rw [lawX, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]

theorem lawY_apply (s : Set ℝ) :
    lawY s = ENNReal.ofReal (1/2) * volume (s ∩ (Icc (-2) (-1) ∪ Icc 1 2)) := by
  rw [lawY, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_Icc.union measurableSet_Icc)]

instance : IsProbabilityMeasure lawX := by
  constructor
  rw [lawX_apply, univ_inter, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

instance : IsProbabilityMeasure lawY := by
  constructor
  have d : Disjoint (Icc (-2:ℝ) (-1)) (Icc 1 2) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  rw [lawY_apply, univ_inter, measure_union d measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem lawX_le : lawX ≤ ENNReal.ofReal (1/2) • volume := by
  refine Measure.le_iff'.2 fun s => ?_
  rw [lawX_apply, Measure.smul_apply, smul_eq_mul]
  gcongr
  exact inter_subset_left

theorem lawY_le : lawY ≤ ENNReal.ofReal (1/2) • volume := by
  refine Measure.le_iff'.2 fun s => ?_
  rw [lawY_apply, Measure.smul_apply, smul_eq_mul]
  gcongr
  exact inter_subset_left

noncomputable def planar : Measure ℂ := (lawX.prod lawY).map Complex.measurableEquivRealProd.symm

instance : IsProbabilityMeasure planar := by
  unfold planar
  exact (Measure.isProbabilityMeasure_map_iff Complex.measurableEquivRealProd.symm.measurable.aemeasurable).2 inferInstance

theorem planar_apply (S : Set ℂ) :
    planar S = (lawX.prod lawY) (Complex.measurableEquivRealProd.symm ⁻¹' S) := by
  rw [planar, MeasurableEquiv.map_apply]

theorem unit_split {u : ℂ} (hu : ‖u‖ = 1) : 1/2 ≤ |u.re| ∨ 1/2 ≤ |u.im| := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    nlinarith
  by_contra! k
  have a := abs_lt.1 k.1
  have b := abs_lt.1 k.2
  nlinarith

theorem planar_strips : Strip.BoundedStrips planar 1 := by
  intro u hu a b hab
  have hm : MeasurableSet {p : ℝ × ℝ | u.re * p.1 + u.im * p.2 ∈ Icc a b} :=
    measurableSet_Icc.preimage (by fun_prop)
  have pre : Complex.measurableEquivRealProd.symm ⁻¹' ((fun z => inner ℝ u z) ⁻¹' Icc a b) =
      {p : ℝ × ℝ | u.re * p.1 + u.im * p.2 ∈ Icc a b} := by
    ext p
    simp only [mem_preimage, inner_eq]
    rfl
  have bound : planar ((fun z => inner ℝ u z) ⁻¹' Icc a b) ≤ ENNReal.ofReal (b - a) := by
    rw [planar_apply, pre]
    rcases unit_split hu with h | h
    · have hα : u.re ≠ 0 := by intro z; rw [z, abs_zero] at h; norm_num at h
      rw [Measure.prod_apply_symm hm]
      calc ∫⁻ y, lawX ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | u.re * p.1 + u.im * p.2 ∈ Icc a b}) ∂lawY
          ≤ ∫⁻ _, ENNReal.ofReal (1/2 * (b - a) / |u.re|) ∂lawY := by
            apply lintegral_mono
            intro y
            exact slice_le (by norm_num) lawX_le hα (u.im * y) a b
        _ ≤ ENNReal.ofReal (b - a) := by
            rw [lintegral_const, measure_univ, mul_one]
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_iff₀ (by positivity)]
            nlinarith [sub_nonneg.2 hab]
    · have hα : u.im ≠ 0 := by intro z; rw [z, abs_zero] at h; norm_num at h
      rw [Measure.prod_apply hm]
      calc ∫⁻ x, lawY (Prod.mk x ⁻¹' {p : ℝ × ℝ | u.re * p.1 + u.im * p.2 ∈ Icc a b}) ∂lawX
          ≤ ∫⁻ _, ENNReal.ofReal (1/2 * (b - a) / |u.im|) ∂lawX := by
            apply lintegral_mono
            intro x
            have e : Prod.mk x ⁻¹' {p : ℝ × ℝ | u.re * p.1 + u.im * p.2 ∈ Icc a b} =
                {y | u.im * y + u.re * x ∈ Icc a b} := by
              ext y; simp only [mem_preimage]; change u.re * x + u.im * y ∈ Icc a b ↔ u.im * y + u.re * x ∈ Icc a b; rw [add_comm]
            change lawY (Prod.mk x ⁻¹' {p : ℝ × ℝ | u.re * p.1 + u.im * p.2 ∈ Icc a b}) ≤ _
            rw [e]
            exact slice_le (by norm_num) lawY_le hα (u.re * x) a b
        _ ≤ ENNReal.ofReal (b - a) := by
            rw [lintegral_const, measure_univ, mul_one]
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_iff₀ (by positivity)]
            nlinarith [sub_nonneg.2 hab]
  rw [one_mul]
  exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) bound

theorem projection_one : planar.map (fun z => inner ℝ (1:ℂ) z) = lawX := by
  have m : Measurable (fun z : ℂ => inner ℝ (1:ℂ) z) := (continuous_const.inner continuous_id).measurable
  rw [planar, Measure.map_map m Complex.measurableEquivRealProd.symm.measurable]
  have e : (fun z : ℂ => inner ℝ (1:ℂ) z) ∘ Complex.measurableEquivRealProd.symm = Prod.fst := by
    funext p; simp only [Function.comp, inner_eq]; simp
  rw [e]
  exact (measurePreserving_fst (μ := lawX) (ν := lawY)).map_eq

theorem projection_I : planar.map (fun z => inner ℝ Complex.I z) = lawY := by
  have m : Measurable (fun z : ℂ => inner ℝ Complex.I z) := (continuous_const.inner continuous_id).measurable
  rw [planar, Measure.map_map m Complex.measurableEquivRealProd.symm.measurable]
  have e : (fun z : ℂ => inner ℝ Complex.I z) ∘ Complex.measurableEquivRealProd.symm = Prod.snd := by
    funext p; simp only [Function.comp, inner_eq]; simp
  rw [e]
  exact (measurePreserving_snd (μ := lawX) (ν := lawY)).map_eq

theorem lawY_gap : lawY (Ioo (-1) 1) = 0 := by
  rw [lawY_apply]
  convert mul_zero _
  convert measure_empty (μ := volume)
  ext x
  simp only [mem_inter_iff, mem_Ioo, mem_union, mem_Icc, mem_empty_iff_false, iff_false]
  rintro ⟨⟨h1, h2⟩, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩ <;> linarith

theorem lawX_pos {r : ℝ} (hr : 0 < r) : lawX (Ioo (-r) r) ≠ 0 := by
  rw [lawX_apply]
  refine mul_ne_zero (by norm_num) ?_
  have hm : 0 < min r 1 := lt_min hr one_pos
  have sub : Ioo (-min r 1) (min r 1) ⊆ Ioo (-r) r ∩ Icc (-1) 1 := by
    intro x hx
    have := min_le_left r 1
    have := min_le_right r 1
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2]⟩
  have pos : volume (Ioo (-min r 1) (min r 1)) ≠ 0 := by
    rw [Real.volume_Ioo]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  exact fun h => pos (measure_mono_null sub h)

theorem no_common_scale : ¬ ∃ (μ : Measure ℝ) (s : ℂ → ℝ), (∀ u : ℂ, ‖u‖ = 1 → 0 < s u) ∧
    ∀ u : ℂ, ‖u‖ = 1 → planar.map (fun z => inner ℝ u z) = μ.map (fun x => s u * x) := by
  rintro ⟨μ, s, pos, h⟩
  have hX := (h 1 (by simp)).symm.trans projection_one
  have hY := (h Complex.I (by simp)).symm.trans projection_I
  have hp : 0 < s 1 := pos 1 (by simp)
  have hq : 0 < s Complex.I := pos _ (by simp)
  have c : 0 < s 1 / s Complex.I := div_pos hp hq
  have same : (fun x => s 1 * x) ⁻¹' Ioo (-(s 1 / s Complex.I)) (s 1 / s Complex.I) =
      (fun x => s Complex.I * x) ⁻¹' Ioo (-1) 1 := by
    ext x
    have k : s 1 * x = (s 1 / s Complex.I) * (s Complex.I * x) := by field_simp
    simp only [mem_preimage, mem_Ioo, k]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  apply lawX_pos c
  rw [← hX, Measure.map_apply (measurable_const_mul (s 1)) measurableSet_Ioo, same,
    ← Measure.map_apply (measurable_const_mul (s Complex.I)) measurableSet_Ioo, hY, lawY_gap]

theorem restrict_symm (c : ℝ≥0∞) {A : Set ℝ} (hA : MeasurableSet A) (h : ∀ x, -x ∈ A ↔ x ∈ A) :
    MeasurePreserving (fun x : ℝ => -x) (c • volume.restrict A) (c • volume.restrict A) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply' hA, Measure.restrict_apply' hA]
  have e : (fun x : ℝ => -x) ⁻¹' s ∩ A = (fun x : ℝ => (-1) * x) ⁻¹' (s ∩ A) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, neg_one_mul, h]
  rw [e, Real.volume_preimage_mul_left (by norm_num : (-1:ℝ) ≠ 0)]
  norm_num

theorem planar_symmetric : MeasurePreserving (fun z : ℂ => -z) planar planar := by
  have hX : MeasurePreserving (fun x : ℝ => -x) lawX lawX :=
    restrict_symm _ measurableSet_Icc (fun x => by simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2])
  have hY : MeasurePreserving (fun x : ℝ => -x) lawY lawY :=
    restrict_symm _ (measurableSet_Icc.union measurableSet_Icc) (fun x => by
      simp only [mem_union, mem_Icc]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> constructor <;> linarith [h.1, h.2])
  have hP := hX.prod hY
  have e := Complex.measurableEquivRealProd.symm.measurable
  refine ⟨measurable_neg, ?_⟩
  have comm : (fun z : ℂ => -z) ∘ Complex.measurableEquivRealProd.symm =
      Complex.measurableEquivRealProd.symm ∘ (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)) := by
    funext p
    apply Complex.ext <;> simp
  rw [planar, Measure.map_map measurable_neg e, comm, ← Measure.map_map e hP.measurable, hP.map_eq]

open IncirclePolynomial in

noncomputable def stretch : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, 3 * p.2)
  invFun p := (p.1, p.2 / 3)
  map_add' p q := Prod.ext rfl (by simp only [Prod.snd_add]; ring)
  map_smul' c p := Prod.ext rfl (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv p := Prod.ext rfl (by simp only; ring)
  right_inv p := Prod.ext rfl (by simp only; ring)

open IncirclePolynomial in
theorem stretch_flips :
    0 < orient (1, 0) (0, 1) (-1, 0) ∧ 0 < orient (stretch (1, 0)) (stretch (0, 1)) (stretch (-1, 0)) ∧
    0 < incircle (1, 0) (0, 1) (-1, 0) (0, -1/2) ∧
    incircle (stretch (1, 0)) (stretch (0, 1)) (stretch (-1, 0)) (stretch (0, -1/2)) < 0 := by
  simp only [stretch, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, incircle, orient, normSq]
  norm_num

theorem shifted_not_common {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ ν : Measure ℂ, ∀ u : ℂ, ‖u‖ = 1 → ν.map (fun z => inner ℝ u z) = NegativeScalar.shifted δ := by
  rintro ⟨ν, h⟩
  exact NegativeScalar.not_symmetric hδ (common_symmetric ν _ h)

theorem shapes_differ :
    IsProbabilityMeasure planar ∧ Strip.BoundedStrips planar 1 ∧
    MeasurePreserving (fun z : ℂ => -z) planar planar ∧
    ¬ ∃ (μ : Measure ℝ) (s : ℂ → ℝ), (∀ u : ℂ, ‖u‖ = 1 → 0 < s u) ∧
      ∀ u : ℂ, ‖u‖ = 1 → planar.map (fun z => inner ℝ u z) = μ.map (fun x => s u * x) :=
  ⟨inferInstance, planar_strips, planar_symmetric, no_common_scale⟩

end MostLikelyDelaunay.NegativePlanar
