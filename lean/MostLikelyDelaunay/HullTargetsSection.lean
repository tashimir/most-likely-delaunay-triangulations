-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullInside
import MostLikelyDelaunay.HullAntiConcentration
import MostLikelyDelaunay.HullProbe

namespace MostLikelyDelaunay.HullTargetsSection

open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullGeometry
open HullSupport HullInside HullAntiConcentration NormalCDF
open scoped Interval

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

noncomputable def probeCentre (m : ℕ) : Point := (10*(m:ℝ), 10*(m:ℝ)^2)

def probeSet (m : ℕ) : Set Point := {y : Point | probeCentre m + y ∈ core m}

noncomputable def probeMass (m : ℕ) : ℝ := standardPair.real (probeSet m)

theorem probeSet_eq (m : ℕ) : probeSet m = HullProbe.probeInCore m := rfl

theorem probeMass_bounds {m : ℕ} (hm : 0 < m) : 7/8 ≤ probeMass m ∧ probeMass m ≤ 1 := by
  have h : 1 - 1/(2:ℝ)^(m+5) ≤ standardPair.real (HullProbe.probeInCore m) :=
    HullProbe.core_probability m hm
  have small : (1:ℝ)/2^(m+5) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ 2^(m+5) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, measureReal_le_one⟩
  rw [probeMass, probeSet_eq]
  linarith

theorem core_box {m : ℕ} {p : Point} (hp : p ∈ core m) :
    0 ≤ p.1 ∧ p.1 ≤ 20*(m:ℝ) ∧ p.2 ≤ 20*(m:ℝ)^2 := by
  have cv : Convex ℝ {p : Point | 0 ≤ p.1 ∧ p.1 ≤ 20*(m:ℝ) ∧ p.2 ≤ 20*(m:ℝ)^2} := by
    intro x hx y hy t u ht hu htu
    obtain ⟨a1, a2, a3⟩ := hx
    obtain ⟨b1, b2, b3⟩ := hy
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by nlinarith [mul_nonneg ht a1, mul_nonneg hu b1], ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left a2 ht, mul_le_mul_of_nonneg_left b2 hu]
    · nlinarith [mul_le_mul_of_nonneg_left a3 ht, mul_le_mul_of_nonneg_left b3 hu]
  refine convexHull_min ?_ cv hp
  rintro z (⟨j, hj, rfl⟩ | rfl | rfl)
  · have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    simp only [mem_ofPred_eq, lower]
    refine ⟨by positivity, by linarith, ?_⟩
    nlinarith [mul_nonneg j0 (sub_nonneg.mpr hj'), sq_nonneg (m:ℝ)]
  · simp only [mem_ofPred_eq, upperLeft]
    exact ⟨le_rfl, by positivity, le_rfl⟩
  · simp only [mem_ofPred_eq, upperRight]
    exact ⟨by positivity, le_rfl, le_rfl⟩

theorem probe_measurable (m : ℕ) : MeasurableSet (probeSet m) := by
  have fin : ({p : Point | ∃ j : ℕ, j ≤ m ∧ p = lower m j} ∪ {upperLeft m, upperRight m}).Finite := by
    apply Set.Finite.union
    · apply ((Set.finite_Iic m).image (lower m)).subset
      rintro p ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · exact Set.toFinite _
  have hc : IsCompact (convexHull ℝ
      ({p : Point | ∃ j : ℕ, j ≤ m ∧ p = lower m j} ∪ {upperLeft m, upperRight m})) :=
    fin.isCompact_convexHull ℝ
  exact hc.isClosed.measurableSet.preimage (continuous_const.add continuous_id).measurable

noncomputable def left (m i : ℕ) : ℝ := 20*(i:ℝ) - 10*(m:ℝ)

noncomputable def cut (m i : ℕ) (z : ℝ) : ℝ :=
  HullSupport.slope m i * (10*(m:ℝ) + z) - 20*i*(i+1:ℝ) - 10*(m:ℝ)^2

theorem cut_bounds {m i : ℕ} (hi : i < m) {z : ℝ} (h1 : left m i ≤ z) (h2 : z ≤ left m i + 20) :
    -(15*(m:ℝ)^2) ≤ cut m i z ∧ cut m i z ≤ -(10*(m:ℝ)^2) := by
  unfold left at h1 h2
  unfold cut HullSupport.slope
  have hi' : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  set d := 10*(m:ℝ) + z - 20*i with hd
  have d0 : 0 ≤ d := by linarith
  have d1 : d ≤ 20 := by linarith
  have e : 10*(m:ℝ) + z = 20*i + d := by linarith
  rw [e]
  constructor
  · nlinarith [sq_nonneg z, mul_nonneg d0 (sub_nonneg.mpr d1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr d1) (mul_nonneg i0 (show (0:ℝ) ≤ m - i by linarith)),
      mul_nonneg d0 (mul_nonneg (show (0:ℝ) ≤ i+1 by linarith) (show (0:ℝ) ≤ m-i-1 by linarith))]

theorem section_strip {m i : ℕ} (hi : i < m) {x : ℝ} (h1 : left m i ≤ x) (h2 : x ≤ left m i + 20) :
    Prod.mk x ⁻¹' probeSet m = Icc (cut m i x) (10*(m:ℝ)^2) := by
  ext y
  simp only [probeSet, mem_preimage, mem_ofPred_eq, mem_Icc, probeCentre, Prod.mk_add_mk]
  unfold left at h1 h2
  constructor
  · intro h
    have ht := core_inside m i hi h
    have hb := (core_box h).2.2
    dsimp only [height] at ht
    dsimp only at hb
    unfold cut
    constructor <;> linarith
  · rintro ⟨lo, up⟩
    unfold cut at lo
    apply vertical hi
    · dsimp only
      linarith
    · dsimp only
      linarith
    · dsimp only [height]
      linarith
    · dsimp only
      linarith

theorem section_outside {m : ℕ} {x : ℝ} (hx : x ∉ Icc (-(10*(m:ℝ))) (10*(m:ℝ))) :
    Prod.mk x ⁻¹' probeSet m = ∅ := by
  ext y
  simp only [probeSet, mem_preimage, mem_ofPred_eq, probeCentre, Prod.mk_add_mk,
    mem_empty_iff_false, iff_false]
  intro h
  have hb := core_box h
  dsimp only at hb
  exact hx ⟨by linarith [hb.1], by linarith [hb.2.1]⟩

theorem interval_mass {u v : ℝ} (h : u ≤ v) :
    (gaussianReal 0 1).real (Icc u v) = alpha * (area v - area u) := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hdiff : Ioc u v = Iic v \ Iic u := by
    ext q
    simp only [mem_Ioc, mem_sdiff, mem_Iic, not_le]
    tauto
  rw [← measureReal_congr (Ioc_ae_eq_Icc (μ := gaussianReal 0 1)), hdiff,
    measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]
  change phi v - phi u = _
  rw [integral_formula, integral_formula]
  ring

theorem mass_formula (m : ℕ) :
    probeMass m = alpha^2 * ∑ i ∈ Finset.range m, ∫ z in left m i..left m i + 20,
      Real.exp (-(z^2)/2) * (area (10*(m:ℝ)^2) - area (cut m i z)) := by
  have hE : MeasurableSet (probeSet m) := probe_measurable m
  let f : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * (gaussianReal 0 1).real (Prod.mk x ⁻¹' probeSet m)
  have fub : probeMass m = ∫ x, f x := by
    have h1 : probeMass m = ∫ x, (gaussianReal 0 1).real (Prod.mk x ⁻¹' probeSet m) ∂(gaussianReal 0 1) := by
      rw [probeMass, measureReal_def, standardPair, Measure.prod_apply hE,
        ← integral_toReal (measurable_measure_prodMk_left (ν := gaussianReal 0 1) hE).aemeasurable
          (ae_of_all _ fun x => measure_lt_top _ _)]
      rfl
    rw [h1, integral_gaussianReal_eq_integral_smul one_ne_zero]
    rfl
  have zero : ∀ x, x ∉ Icc (-(10*(m:ℝ))) (10*(m:ℝ)) → f x = 0 := by
    intro x hx
    simp only [f, section_outside hx, measureReal_empty, mul_zero]
  have whole : ∫ x, f x = ∫ x in -(10*(m:ℝ))..10*(m:ℝ), f x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith [show (0:ℝ) ≤ 10*(m:ℝ) by positivity])]
  have fint : Integrable f := by
    refine (integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((measurable_gaussianPDFReal 0 1).mul
        (measurable_measure_prodMk_left (ν := gaussianReal 0 1) hE).ennreal_toReal).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
        abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x) measureReal_le_one
  have split : ∫ x in -(10*(m:ℝ))..10*(m:ℝ), f x =
      ∑ i ∈ Finset.range m, ∫ x in left m i..left m i + 20, f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun k : ℕ => left m k) (n := m) (fun k _ => fint.intervalIntegrable)
    have e0 : left m 0 = -(10*(m:ℝ)) := by unfold left; push_cast; ring
    have em : left m m = 10*(m:ℝ) := by unfold left; ring
    have es : ∀ k : ℕ, left m (k+1) = left m k + 20 := by intro k; unfold left; push_cast; ring
    simp only [es] at h
    rw [e0, em] at h
    exact h.symm
  have strip : ∀ i ∈ Finset.range m, ∫ x in left m i..left m i + 20, f x =
      alpha^2 * ∫ z in left m i..left m i + 20,
        Real.exp (-(z^2)/2) * (area (10*(m:ℝ)^2) - area (cut m i z)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hc : cut m i x ≤ 10*(m:ℝ)^2 := by
      linarith [(cut_bounds hi hx.1 hx.2).2, sq_nonneg (m:ℝ)]
    simp only [f]
    rw [section_strip hi hx.1 hx.2, interval_mass hc, density]
    ring
  rw [fub, whole, split, Finset.sum_congr rfl strip, ← Finset.mul_sum]

end MostLikelyDelaunay.HullTargetsSection
