-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.RemarksPerturbation
import MostLikelyDelaunay.RankPerturb
import MostLikelyDelaunay.NormalCDF
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MostLikelyDelaunay.Translation
open LineDensity LinePath GaussianShift NormalCDF

noncomputable section

theorem energy_nonneg {n} (u : Vector n) : 0 ≤ energy u :=
  Finset.sum_nonneg fun i _ => sq_nonneg (u i)

def length {n} (u : Vector n) : ℝ := Real.sqrt (energy u)

theorem length_nonneg {n} (u : Vector n) : 0 ≤ length u := Real.sqrt_nonneg _

def spread {n} (u : Vector n) : ℝ≥0 := ⟨energy u, energy_nonneg u⟩

theorem spread_coe {n} (u : Vector n) : (spread u : ℝ) = energy u := rfl

theorem measurable_scalar {n} (u : Vector n) : Measurable (scalar u) := by
  unfold scalar; fun_prop

theorem scalar_law_gaussian {n} (u : Vector n) :
    (base n).map (scalar u) = gaussianReal 0 (spread u) := by
  have hm := measurable_scalar u
  have : IsProbabilityMeasure ((base n).map (scalar u)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have each (x : Vector n) : Complex.exp (t * scalar u x * Complex.I) =
      ∏ i, Complex.exp ((t * u i : ℝ) * x i * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [scalar, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [each]
  change (∫ x : Fin n → ℝ, ∏ i, Complex.exp ((t * u i : ℝ) * x i * Complex.I)
    ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
  rw [integral_fintype_prod_eq_prod (fun i (y : ℝ) => Complex.exp ((t * u i : ℝ) * y * Complex.I))
    (μ := fun _ => gaussianReal 0 1)]
  have one (i : Fin n) : ∫ y, Complex.exp ((t * u i : ℝ) * y * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-((t * u i : ℝ) : ℂ) ^ 2 / 2) := by
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [one]
  rw [← Complex.exp_sum]
  congr 1
  simp only [spread_coe, energy, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul]
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem scalar_law {n} (u : Vector n) :
    (base n).map (scalar u) = (gaussianReal 0 1).map (fun z => length u * z) := by
  rw [scalar_law_gaussian, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp only [length, NNReal.coe_mk, spread_coe, Real.sq_sqrt (energy_nonneg u)]

private theorem scalar_event {n} (u : Vector n) {A : Set ℝ} (hA : MeasurableSet A) :
    (base n).real (scalar u ⁻¹' A) = (gaussianReal 0 1).real ((fun z => length u * z) ⁻¹' A) := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_scalar u) hA, scalar_law,
    Measure.map_apply (by fun_prop) hA]

def half {n} (u : Vector n) : Set (Vector n) := {x | energy u / 2 < scalar u x}

theorem measurable_half {n} (u : Vector n) : MeasurableSet (half u) :=
  measurableSet_lt measurable_const (measurable_scalar u)

theorem shift_law {n} (d : Vector n) : (base n).map (fun x => x + d) = joint d 1 := by
  have map := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun i (x : ℝ) => x + d i) (fun _ => (measurable_add_const _).aemeasurable)
  simp_rw [gaussianReal_map_add_const, zero_add] at map
  exact map

private theorem shifted_half {n} (u : Vector n) :
    (fun x => x + u) ⁻¹' half u = scalar u ⁻¹' Set.Ioi (-(energy u) / 2) := by
  ext x
  have e : scalar u (x + u) = scalar u x + energy u := by
    simp only [scalar, energy, Pi.add_apply, mul_add, Finset.sum_add_distrib, sq]
  simp only [half, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, e]
  constructor <;> intro h <;> linarith

private theorem tail (s : ℝ) (hs : 0 < s) (c : ℝ) :
    (gaussianReal 0 1).real ((fun z => s * z) ⁻¹' Set.Ioi c) = 1 - phi (c / s) := by
  have e : (fun z => s * z) ⁻¹' Set.Ioi c = (Set.Iic (c / s))ᶜ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Iic, not_le]
    rw [div_lt_iff₀ hs, mul_comm]
  rw [e, probReal_compl_eq_one_sub measurableSet_Iic]
  rfl

theorem half_gap {n} (u : Vector n) :
    (joint u 1).real (half u) - (base n).real (half u) = 2 * phi (length u / 2) - 1 := by
  have moved : (joint u 1).real (half u) = (base n).real (scalar u ⁻¹' Set.Ioi (-(energy u) / 2)) := by
    rw [← shift_law, measureReal_def, measureReal_def, Measure.map_apply (measurable_add_const u)
      (measurable_half u), shifted_half]
  have still : half u = scalar u ⁻¹' Set.Ioi (energy u / 2) := rfl
  rw [moved, still, scalar_event u measurableSet_Ioi, scalar_event u measurableSet_Ioi]
  have sq : energy u = length u ^ 2 := (Real.sq_sqrt (energy_nonneg u)).symm
  rcases (length_nonneg u).eq_or_lt with z | pos
  · have e0 : energy u = 0 := by rw [sq, ← z]; ring
    rw [← z, e0]
    simp only [neg_zero, zero_div, at_zero]
    norm_num
  · rw [tail _ pos, tail _ pos, sq]
    have a : -(length u ^ 2) / 2 / length u = -(length u / 2) := by field_simp
    have b : length u ^ 2 / 2 / length u = length u / 2 := by field_simp
    rw [a, b, symmetry]
    ring

private theorem tilt_meas {n} (d : Vector n) : Measurable (tilt d) := by
  unfold tilt scalar energy
  fun_prop

private theorem exp_score {n} (d : Vector n) (c : ℝ) (x : Vector n) :
    Real.exp (c * scalar d x) = ∏ i, Real.exp ((c*d i)*x i) := by
  simp only [scalar, Finset.mul_sum, mul_assoc, Real.exp_sum]

private theorem score_int {n} (d : Vector n) (c : ℝ) :
    Integrable (fun x => Real.exp (c * scalar d x)) (base n) := by
  simp only [exp_score]
  exact Integrable.fintype_prod fun i => integrable_exp_mul_gaussianReal _

private theorem score_mean {n} (d : Vector n) (c : ℝ) :
    ∫ x, Real.exp (c * scalar d x) ∂(base n) = Real.exp (c^2 * energy d / 2) := by
  simp only [exp_score]
  change (∫ x : Fin n → ℝ, ∏ i, Real.exp (c*d i*x i) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
  rw [integral_fintype_prod_eq_prod (fun i (u : ℝ) => Real.exp ((c*d i)*u))
    (μ := fun _ => gaussianReal 0 1)]
  have each (i : Fin n) : ∫ x, Real.exp ((c*d i)*x) ∂gaussianReal 0 1 = Real.exp ((c*d i)^2/2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) (c*d i)
  simp_rw [each]
  rw [←Real.exp_sum]
  congr 1
  simp [mul_pow,energy,Finset.mul_sum,Finset.sum_div]

private theorem tilt_int {n} (d : Vector n) : Integrable (tilt d) (base n) := by
  change Integrable (fun x => Real.exp (scalar d x-energy d/2)) (base n)
  simpa only [Real.exp_sub,one_mul,div_eq_mul_inv] using (score_int d 1).mul_const (Real.exp (energy d/2))⁻¹

private theorem tilt_mean {n} (d : Vector n) : ∫ x, tilt d x ∂(base n) = 1 := by
  simp only [tilt,Real.exp_sub,integral_div]
  have h := score_mean d 1
  rw [show (∫ x, Real.exp (scalar d x) ∂(base n)) = Real.exp (energy d/2) by simpa using h,
    div_self (Real.exp_ne_zero _)]

private theorem bounded_int {n} (μ : Measure (Vector n)) [IsProbabilityMeasure μ] {g : Vector n → ℝ}
    (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) : Integrable g μ :=
  (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

private theorem bounded_norm {n} {g : Vector n → ℝ} (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1)
    (x : Vector n) : ‖g x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x

private theorem change {n} (u : Vector n) {g : Vector n → ℝ} (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    ∫ x, g x ∂(joint u 1) - ∫ x, g x ∂(base n) = ∫ x, g x * (tilt u x - 1) ∂(base n) := by
  have dens : ∫ x, g x ∂(joint u 1) = ∫ x, g x * tilt u x ∂(base n) := by
    rw [shifted_law, integral_withDensity_eq_integral_toReal_smul (tilt_meas u).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext x
    rw [ENNReal.toReal_ofReal (show 0 ≤ tilt u x from (Real.exp_pos _).le), smul_eq_mul, mul_comm]
  have tg : Integrable (fun x => g x * tilt u x) (base n) :=
    (tilt_int u).bdd_mul hg.aestronglyMeasurable (ae_of_all _ (bounded_norm h0 h1))
  have gi := bounded_int (base n) hg h0 h1
  have e : (fun x => g x * (tilt u x - 1)) = fun x => g x * tilt u x - g x := by
    funext x; ring
  rw [dens, e, integral_sub tg gi]

private theorem indicator_bounds {n} (S : Set (Vector n)) :
    (∀ x, 0 ≤ S.indicator (1 : Vector n → ℝ) x) ∧ ∀ x, S.indicator (1 : Vector n → ℝ) x ≤ 1 :=
  ⟨fun x => by by_cases hx : x ∈ S <;> simp [hx], fun x => by by_cases hx : x ∈ S <;> simp [hx]⟩

private theorem upper {n} (u : Vector n) {g : Vector n → ℝ} (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    ∫ x, g x ∂(joint u 1) - ∫ x, g x ∂(base n) ≤ 2 * phi (length u / 2) - 1 := by
  obtain ⟨i0, i1⟩ := indicator_bounds (half u)
  have hi : Measurable ((half u).indicator (1 : Vector n → ℝ)) :=
    measurable_one.indicator (measurable_half u)
  have exact := change u hi i0 i1
  rw [integral_indicator_one (measurable_half u), integral_indicator_one (measurable_half u),
    half_gap] at exact
  rw [exact, change u hg h0 h1]
  have fi : Integrable (fun x => tilt u x - 1) (base n) := (tilt_int u).sub (integrable_const 1)
  refine integral_mono (fi.bdd_mul hg.aestronglyMeasurable (ae_of_all _ (bounded_norm h0 h1)))
    (fi.bdd_mul hi.aestronglyMeasurable (ae_of_all _ (bounded_norm i0 i1))) fun x => ?_
  by_cases hx : x ∈ half u
  · have big : 0 ≤ tilt u x - 1 := by
      have : 0 < scalar u x - energy u / 2 := by
        simp only [half, Set.mem_ofPred_eq] at hx; linarith
      have := Real.one_lt_exp_iff.mpr this
      simp only [tilt]; linarith
    simp only [Set.indicator_of_mem hx, Pi.one_apply]
    exact mul_le_mul_of_nonneg_right (h1 x) big
  · have small : tilt u x - 1 ≤ 0 := by
      have : scalar u x - energy u / 2 ≤ 0 := by
        simp only [half, Set.mem_ofPred_eq, not_lt] at hx; linarith
      have := Real.exp_le_one_iff.mpr this
      simp only [tilt]; linarith
    simp only [Set.indicator_of_notMem hx, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (h0 x) small

theorem function_bound {n} (u : Vector n) {g : Vector n → ℝ} (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    |∫ x, g x ∂(joint u 1) - ∫ x, g x ∂(base n)| ≤ 2 * phi (length u / 2) - 1 := by
  have : IsProbabilityMeasure (joint u 1) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have a := upper u hg h0 h1
  have b := upper u (g := fun x => 1 - g x) (measurable_const.sub hg) (fun x => by linarith [h1 x])
    (fun x => by linarith [h0 x])
  rw [integral_sub (integrable_const 1) (bounded_int _ hg h0 h1),
    integral_sub (integrable_const 1) (bounded_int _ hg h0 h1)] at b
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at b
  exact abs_le.mpr ⟨by linarith, a⟩

theorem event_bound {n} (u : Vector n) {E : Set (Vector n)} (hE : MeasurableSet E) :
    |(joint u 1).real E - (base n).real E| ≤ 2 * phi (length u / 2) - 1 := by
  obtain ⟨i0, i1⟩ := indicator_bounds E
  have h := function_bound u (measurable_one.indicator hE) i0 i1
  rwa [integral_indicator_one hE, integral_indicator_one hE] at h

private theorem area_le {r : ℝ} (hr : 0 ≤ r) : area r ≤ r := by
  unfold area
  have h := intervalIntegral.integral_mono_on (μ := volume) hr
    (f := fun x : ℝ => Real.exp (-(x^2)/2)) (g := fun _ => (1:ℝ))
    (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const
    (fun x _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  simpa using h

theorem exact_le_linear {s : ℝ} (hs : 0 ≤ s) :
    2 * phi (s / 2) - 1 ≤ s / Real.sqrt (2 * Real.pi) := by
  rw [integral_formula]
  have a := area_le (show 0 ≤ s / 2 by positivity)
  have p := alpha_range.1
  have e : s / Real.sqrt (2 * Real.pi) = 2 * alpha * (s / 2) := by
    unfold alpha; field_simp
  rw [e]
  nlinarith

theorem linear_le_half {s : ℝ} (hs : 0 ≤ s) : s / Real.sqrt (2 * Real.pi) ≤ s / 2 := by
  have two : (2:ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi]
  exact div_le_div_of_nonneg_left hs (by norm_num) two

theorem exact_le_previous {n} (u : Vector n) :
    2 * phi (length u / 2) - 1 ≤ Real.sqrt (Real.exp (energy u) - 1) / 2 := by
  have h := (exact_le_linear (length_nonneg u)).trans (linear_le_half (length_nonneg u))
  refine h.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [length]
  apply Real.sqrt_le_sqrt
  have := Real.add_one_le_exp (energy u)
  linarith

def square (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

def law {n} (μ : Vector n) (σ : ℝ) : Measure (Vector n) := joint μ (square σ)

instance {n} (μ : Vector n) (σ : ℝ) : IsProbabilityMeasure (law μ σ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem square_one : square 1 = 1 := by
  ext
  exact one_pow 2

private theorem affine_law {n} (σ : ℝ) (w c : Vector n) :
    (joint w 1).map (fun x i => σ * x i + c i) = law (fun i => σ * w i + c i) σ := by
  have map := Measure.pi_map_pi (μ := fun i : Fin n => gaussianReal (w i) 1)
    (f := fun i (x : ℝ) => σ * x + c i) (fun _ => by fun_prop)
  have each (i : Fin n) : (gaussianReal (w i) 1).map (fun x => σ * x + c i) =
      gaussianReal (σ * w i + c i) (square σ) := by
    rw [show (fun x => σ * x + c i) = (fun x => x + c i) ∘ (fun x => σ * x) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_one]
    rfl
  simp_rw [each] at map
  exact map

def tv {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  sSup {r | ∃ E, MeasurableSet E ∧ r = |P.real E - Q.real E|}

private theorem reduce {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector n) :
    law μ σ = (joint (fun i => (μ i - μ' i) / σ) 1).map (fun x i => σ * x i + μ' i) ∧
    law μ' σ = (base n).map (fun x i => σ * x i + μ' i) ∧
    Measurable (fun (x : Vector n) i => σ * x i + μ' i) ∧
    length (fun i => (μ i - μ' i) / σ) / 2 = length (μ - μ') / (2 * σ) := by
  refine ⟨?_, ?_, by fun_prop, ?_⟩
  · rw [affine_law]
    congr 1
    funext i
    field_simp
    ring
  · rw [affine_law]
    congr 1
    funext i
    simp
  · have e : energy (fun i => (μ i - μ' i) / σ) = energy (μ - μ') / σ ^ 2 := by
      simp only [energy, div_pow, Finset.sum_div, Pi.sub_apply]
    rw [length, length, e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hσ.le]
    field_simp

theorem shift_bound {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector n) {E : Set (Vector n)}
    (hE : MeasurableSet E) :
    |(law μ σ).real E - (law μ' σ).real E| ≤ 2 * phi (length (μ - μ') / (2 * σ)) - 1 := by
  obtain ⟨l, l', hS, e⟩ := reduce hσ μ μ'
  rw [l, l', ← e, measureReal_def, measureReal_def, Measure.map_apply hS hE,
    Measure.map_apply hS hE]
  exact event_bound _ (hS hE)

theorem shift_attained {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector n) :
    ∃ E, MeasurableSet E ∧
      (law μ σ).real E - (law μ' σ).real E = 2 * phi (length (μ - μ') / (2 * σ)) - 1 := by
  obtain ⟨l, l', hS, e⟩ := reduce hσ μ μ'
  let w : Vector n := fun i => (μ i - μ' i) / σ
  let back : Vector n → Vector n := fun y i => (y i - μ' i) / σ
  have hb : Measurable back := by fun_prop
  refine ⟨back ⁻¹' half w, hb (measurable_half w), ?_⟩
  have pre : (fun (x : Vector n) i => σ * x i + μ' i) ⁻¹' (back ⁻¹' half w) = half w := by
    ext x
    have : back (fun i => σ * x i + μ' i) = x := by
      funext i; simp only [back]; field_simp; ring
    simp only [Set.mem_preimage, this]
  rw [l, l', ← e, measureReal_def, measureReal_def, Measure.map_apply hS (hb (measurable_half w)),
    Measure.map_apply hS (hb (measurable_half w)), pre]
  exact half_gap w

theorem total_variation {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector n) :
    IsGreatest {r | ∃ E, MeasurableSet E ∧ r = |(law μ σ).real E - (law μ' σ).real E|}
      (2 * phi (length (μ - μ') / (2 * σ)) - 1) ∧
    tv (law μ σ) (law μ' σ) = 2 * phi (length (μ - μ') / (2 * σ)) - 1 := by
  have g : IsGreatest {r | ∃ E, MeasurableSet E ∧ r = |(law μ σ).real E - (law μ' σ).real E|}
      (2 * phi (length (μ - μ') / (2 * σ)) - 1) := by
    obtain ⟨E, hE, eq⟩ := shift_attained hσ μ μ'
    refine ⟨⟨E, hE, ?_⟩, ?_⟩
    · have b := shift_bound hσ μ μ' hE
      rw [eq] at b ⊢
      have nn := (abs_nonneg _).trans b
      exact (abs_of_nonneg nn).symm
    · rintro r ⟨F, hF, rfl⟩
      exact shift_bound hσ μ μ' hF
  exact ⟨g, g.csSup_eq⟩

theorem translation_chain {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector n) :
    tv (law μ σ) (law μ' σ) = 2 * phi (length (μ - μ') / (2 * σ)) - 1 ∧
    2 * phi (length (μ - μ') / (2 * σ)) - 1 ≤ length (μ - μ') / (σ * Real.sqrt (2 * Real.pi)) ∧
    length (μ - μ') / (σ * Real.sqrt (2 * Real.pi)) ≤ length (μ - μ') / (2 * σ) := by
  have s0 : 0 ≤ length (μ - μ') / σ := div_nonneg (length_nonneg _) hσ.le
  have a := exact_le_linear s0
  have b := linear_le_half s0
  have e1 : length (μ - μ') / σ / 2 = length (μ - μ') / (2 * σ) := by
    rw [div_div, mul_comm]
  have e2 : length (μ - μ') / σ / Real.sqrt (2 * Real.pi) =
      length (μ - μ') / (σ * Real.sqrt (2 * Real.pi)) := by rw [div_div]
  rw [e1, e2] at a
  rw [e1, e2] at b
  exact ⟨(total_variation hσ μ μ').2, a, b⟩

def typeProb {n} (σ : ℝ) (μ : Vector (n+n)) (T : Reduction.Faces n) : ℝ :=
  (law μ σ).real (TieWitness.event T)

theorem pinsker_types {n} {σ : ℝ} (hσ : 0 < σ) (μ μ' : Vector (n+n))
    (T : Reduction.Faces n) :
    |typeProb σ μ T - typeProb σ μ' T| ≤ 2 * phi (length (μ - μ') / (2 * σ)) - 1 ∧
    |typeProb σ μ T - typeProb σ μ' T| ≤ length (μ - μ') / (σ * Real.sqrt (2 * Real.pi)) ∧
    |typeProb σ μ T - typeProb σ μ' T| ≤ length (μ - μ') / (2 * σ) := by
  have h := shift_bound hσ μ μ' (TieWitness.measurable_event T)
  obtain ⟨_, a, b⟩ := translation_chain hσ μ μ'
  exact ⟨h, h.trans a, (h.trans a).trans b⟩

theorem prob_eq {n} (a : Vector (n+n)) (T : Reduction.Faces n) :
    RationalMode.prob a T = typeProb 1 a T := by
  simp only [RationalMode.prob, typeProb, law, square_one]

theorem prob_shift {n} (a a' : Vector (n+n)) (T : Reduction.Faces n) :
    |RationalMode.prob a T - RationalMode.prob a' T| ≤ length (a - a') / 2 := by
  have h := (pinsker_types one_pos a a' T).2.2
  rwa [← prob_eq, ← prob_eq, mul_one] at h

section Remark
open IncirclePolynomial StabilityFaces StabilityGeneric TypeClassifier
open Reduction GaussianFour GaussianFourEvent GaussianFourGeometry
open RemarksPerturbation

private theorem actual_meas (T : Faces 4) : MeasurableSet (actualEvent T) := by
  let : MeasurableSpace (Option (Faces 4)) := ⊤
  let : MeasurableSingletonClass (Option (Faces 4)) := ⟨fun _ => trivial⟩
  have h : Measurable fun x : Vector 8 => actual x := by
    refine Measurable.of_eval fun i => ?_
    unfold actual raw
    exact ((measurable_const.add (measurable_const.mul (measurable_pi_apply _))).prodMk
      (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))
  exact (TypeClassifier.measurable.comp h) (measurableSet_singleton (some T))

private theorem moved_eq (m : Sites (Fin 4)) (x : Vector 8) : moved m x = actual (x + offset m) := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [moved, actual, raw, offset, centres] <;> ring

private theorem moved_law (m : Sites (Fin 4)) (T : Faces 4) :
    (base 8).real (movedEvent m T) = (joint (offset m) 1).real (actualEvent T) := by
  rw [← shift_law, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_add_const _) (actual_meas T)]
  congr 2
  ext x
  change classify (moved m x) = some T ↔ classify (actual (x + offset m)) = some T
  rw [moved_eq]

theorem offset_length (m : Sites (Fin 4)) : length (offset m) = Real.sqrt (gap m) / 20 := by
  have e : energy (offset m) = gap m / 400 := by
    simp [energy, offset, gap, normSq, Fin.sum_univ_succ, centres, GridCurves.realPoint]
    ring
  rw [length, e, Real.sqrt_div' _ (by norm_num),
    show (400:ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem type_shift_exact (m : Sites (Fin 4)) (T : Faces 4) :
    |(base 8).real (movedEvent m T) - (base 8).real (actualEvent T)| ≤
      2 * phi (Real.sqrt (gap m) / 40) - 1 ∧
    2 * phi (Real.sqrt (gap m) / 40) - 1 ≤ Real.sqrt (gap m) / (20 * Real.sqrt (2 * Real.pi)) ∧
    Real.sqrt (gap m) / (20 * Real.sqrt (2 * Real.pi)) ≤ Real.sqrt (gap m) / 40 := by
  have s0 : 0 ≤ Real.sqrt (gap m) / 20 := by positivity
  have a := exact_le_linear s0
  have b := linear_le_half s0
  have e1 : Real.sqrt (gap m) / 20 / 2 = Real.sqrt (gap m) / 40 := by ring
  have e2 : Real.sqrt (gap m) / 20 / Real.sqrt (2 * Real.pi) =
      Real.sqrt (gap m) / (20 * Real.sqrt (2 * Real.pi)) := by rw [div_div]
  rw [e1, e2] at a
  rw [e1, e2] at b
  have h := event_bound (offset m) (actual_meas T)
  rw [offset_length, e1] at h
  rw [moved_law]
  exact ⟨h, a, b⟩

theorem constant_lt {m : Sites (Fin 4)} (close : gap m < 0.23 ^ 2) :
    Real.sqrt (gap m) / 40 < 0.0058 ∧ Real.sqrt (gap m) / (20 * Real.sqrt (2 * Real.pi)) < 0.0047 := by
  have r : Real.sqrt (gap m) < 0.23 := (Real.sqrt_lt' (by norm_num)).2 close
  have three : 3 < Real.pi := by
    have h := Real.sin_lt (show 0 < Real.pi / 6 by positivity)
    rw [Real.sin_pi_div_six] at h
    linarith
  have big : (2.449:ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg (gap m)]

theorem remark_constant (m : Sites (Fin 4)) (close : gap m < 0.23 ^ 2)
    (inside : StrictlyInside (m 0) (m 1) (m 2) (m 3)) :
    (NoCollinear m ∧ NoCocircular m ∧ classify m = some centreFaces) ∧
    (∀ T, |(base 8).real (movedEvent m T) - (base 8).real (actualEvent T)| ≤
      Real.sqrt (gap m) / 40) ∧
    Real.sqrt (gap m) / 40 < 0.0058 ∧
    ∀ S : Finset (Fin 4),
      (S.card = 2 → 0.0981 < (base 8).real (movedEvent m (encode S))) ∧
      (S.card = 3 → (base 8).real (movedEvent m (encode S)) < 0.0978) := by
  obtain ⟨g, -, -, -, conv⟩ := remark m close inside
  refine ⟨g, fun T => ?_, (constant_lt close).1, conv⟩
  obtain ⟨h, a, b⟩ := type_shift_exact m T
  exact (h.trans a).trans b

end Remark

private theorem coordinate {n : ℕ} (hn : 1 ≤ n) (i : Fin (n+n)) :
    0 ≤ RankPerturb.means n i ∧
      RankPerturb.means n i ≤ (n:ℝ)^2 / (n.factorial:ℝ)^3 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [RankPerturb.means, Fin.append_left]
    have r : (j:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact ⟨by positivity, div_le_div_of_nonneg_right
      (r.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr n1)])) (by positivity)⟩
  · rw [RankPerturb.means, Fin.append_right]
    have r : (j:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨by positivity, div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) r _) (by positivity)⟩

theorem rank_close {n : ℕ} (hn : 1 ≤ n) (T : Reduction.Faces n) :
    |RationalMode.prob (RankPerturb.means n) T -
        RationalMode.prob (0 : Vector (n+n)) T| ≤
      length (RankPerturb.means n) / 2 ∧
    length (RankPerturb.means n) / 2 ≤ (n:ℝ)^3 / (n.factorial:ℝ)^3 := by
  have h := prob_shift (RankPerturb.means n) 0 T
  rw [sub_zero] at h
  refine ⟨h, ?_⟩
  set c := (n:ℝ)^2 / (n.factorial:ℝ)^3 with hc
  have c0 : 0 ≤ c := by positivity
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have en : energy (RankPerturb.means n) ≤ (2 * n * c) ^ 2 := by
    calc energy (RankPerturb.means n)
        ≤ ∑ _i : Fin (n+n), c ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (coordinate hn i).1 (coordinate hn i).2 2
      _ = 2 * n * c ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * n * c) ^ 2 := by nlinarith [sq_nonneg c, mul_nonneg (sub_nonneg.mpr n1) (sq_nonneg c)]
  have l : length (RankPerturb.means n) ≤ 2 * n * c := by
    rw [length]
    calc Real.sqrt (energy (RankPerturb.means n)) ≤ Real.sqrt ((2 * n * c) ^ 2) :=
          Real.sqrt_le_sqrt en
      _ = 2 * n * c := Real.sqrt_sq (by positivity)
  have e : 2 * (n:ℝ) * c / 2 = (n:ℝ)^3 / (n.factorial:ℝ)^3 := by
    rw [hc]; ring
  rw [← e]
  linarith

end
end MostLikelyDelaunay.Translation
