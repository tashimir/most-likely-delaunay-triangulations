-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.LinePath
import MostLikelyDelaunay.HullAntiConcentration
import Mathlib.Probability.Moments.Variance

noncomputable section

namespace MostLikelyDelaunay.Variances

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

def Comparison (a b : ℝ) (v w : ℝ≥0) : Prop :=
  ∀ x y : ℝ, x < y →
    gaussianPDFReal b w x * gaussianPDFReal a v y ≤ gaussianPDFReal a v x * gaussianPDFReal b w y

def gap (a b : ℝ) (v w : ℝ≥0) (x y : ℝ) : ℝ :=
  (y - x) / 2 * ((x + y - 2 * a) / v - (x + y - 2 * b) / w)

theorem ratio (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) (x y : ℝ) :
    gaussianPDFReal a v x * gaussianPDFReal b w y =
      gaussianPDFReal b w x * gaussianPDFReal a v y * Real.exp (gap a b v w x y) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hw' : (w : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hw
  have key : -(x - a) ^ 2 / (2 * v) + -(y - b) ^ 2 / (2 * w) =
      -(x - b) ^ 2 / (2 * w) + -(y - a) ^ 2 / (2 * v) + gap a b v w x y := by
    unfold gap; field_simp; ring
  simp only [gaussianPDFReal]
  calc _ = (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * w))⁻¹ *
        Real.exp (-(x - a) ^ 2 / (2 * v) + -(y - b) ^ 2 / (2 * w)) := by
          rw [Real.exp_add]; ring
    _ = _ := by rw [key, Real.exp_add, Real.exp_add]; ring

theorem comparison_at (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) {x y : ℝ} (hxy : x < y) :
    gaussianPDFReal b w x * gaussianPDFReal a v y ≤ gaussianPDFReal a v x * gaussianPDFReal b w y ↔
      0 ≤ (x + y - 2 * a) / v - (x + y - 2 * b) / w := by
  rw [ratio a b hv hw x y]
  have P : 0 < gaussianPDFReal b w x * gaussianPDFReal a v y :=
    mul_pos (gaussianPDFReal_pos _ _ _ hw) (gaussianPDFReal_pos _ _ _ hv)
  rw [le_mul_iff_one_le_right P, Real.one_le_exp_iff, gap,
    mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < (y - x) / 2)]

theorem comparison_iff (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    Comparison a b v w ↔ v = w ∧ a ≤ b := by
  have vp : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have wp : (0 : ℝ) < w := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  have affine : ∀ t : ℝ, (t - 2 * a) / (v : ℝ) - (t - 2 * b) / w =
      t * (1 / v - 1 / w) + (2 * b / w - 2 * a / v) := fun t => by ring
  constructor
  · intro h
    by_cases e : v = w
    · subst e
      refine ⟨rfl, ?_⟩
      have h1 := (comparison_at a b hv hv (show (0 : ℝ) < 1 by norm_num)).mp (h 0 1 (by norm_num))
      rw [show (0 + 1 - 2 * a) / (v : ℝ) - (0 + 1 - 2 * b) / v = 2 * (b - a) / v by ring] at h1
      by_contra hab
      have : 2 * (b - a) / (v : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith) vp
      linarith
    · exfalso
      have c : (1 : ℝ) / v - 1 / w ≠ 0 := by
        intro hc
        apply e
        have h2 := sub_eq_zero.mp hc
        rw [div_eq_div_iff vp.ne' wp.ne'] at h2
        exact NNReal.coe_injective (by linarith)
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (1 / v - 1 / w) = -(2 * b / w - 2 * a / v + 1) :=
        ⟨_, div_mul_cancel₀ _ c⟩
      have h1 := (comparison_at a b hv hw (show s / 2 - 1 / 2 < s / 2 + 1 / 2 by linarith)).mp
        (h _ _ (by linarith))
      rw [show s / 2 - 1 / 2 + (s / 2 + 1 / 2) = s by ring, affine] at h1
      linarith
  · rintro ⟨rfl, hab⟩ x y hxy
    rw [comparison_at a b hv hv hxy,
      show (x + y - 2 * a) / (v : ℝ) - (x + y - 2 * b) / v = 2 * (b - a) / v by ring]
    exact div_nonneg (by linarith) vp.le

theorem fails (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    ¬ Comparison a b v w := fun h => hvw ((comparison_iff a b hv hw).mp h).1

theorem explicit :
    gaussianPDFReal 0 1 (-2) * gaussianPDFReal 1 4 0 =
        gaussianPDFReal 1 4 (-2) * gaussianPDFReal 0 1 0 * Real.exp (-1) ∧
      gaussianPDFReal 0 1 (-2) * gaussianPDFReal 1 4 0 <
        gaussianPDFReal 1 4 (-2) * gaussianPDFReal 0 1 0 := by
  have e : gaussianPDFReal 0 1 (-2) * gaussianPDFReal 1 4 0 =
      gaussianPDFReal 1 4 (-2) * gaussianPDFReal 0 1 0 * Real.exp (-1) := by
    rw [ratio 0 1 one_ne_zero (by norm_num) (-2) 0]
    congr 2
    unfold gap; norm_num
  refine ⟨e, ?_⟩
  rw [e]
  have P : 0 < gaussianPDFReal 1 4 (-2) * gaussianPDFReal 0 1 0 :=
    mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  exact mul_lt_of_lt_one_right P (by simp)

def joint {n : ℕ} (μ : Fin n → ℝ) (v : Fin n → ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal (μ i) (v i)

instance joint_probability {n : ℕ} (μ : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    IsProbabilityMeasure (joint μ v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

def orderProbability {n : ℕ} (μ : Fin n → ℝ) (v : Fin n → ℝ≥0) (π : Equiv.Perm (Fin n)) : ℝ :=
  (joint μ v).real (LineDensity.orderEvent π)

def pathProbability {n : ℕ} (μ : Fin n → ℝ) (v : Fin n → ℝ≥0) (π : Equiv.Perm (Fin n)) : ℝ :=
  orderProbability μ v π + orderProbability μ v (LinePath.reverse π)

theorem common_order {n : ℕ} (μ : Fin n → ℝ) (v : ℝ≥0) (π : Equiv.Perm (Fin n)) :
    orderProbability μ (fun _ => v) π = LineDensity.orderProbability μ v π := rfl

theorem common_path {n : ℕ} (hn : 2 ≤ n) (μ : Fin n → ℝ) (v : ℝ≥0) (π : Equiv.Perm (Fin n)) :
    pathProbability μ (fun _ => v) π = LinePath.probability μ v π :=
  (LinePath.probability_eq hn μ v π).symm

theorem marginal {n : ℕ} (μ : Fin n → ℝ) (v : Fin n → ℝ≥0) (i : Fin n) {s : Set ℝ}
    (hs : MeasurableSet s) : (joint μ v).real {x | x i ∈ s} = (gaussianReal (μ i) (v i)).real s := by
  unfold Measure.real joint
  rw [show {x : Fin n → ℝ | x i ∈ s} = Function.eval i ⁻¹' s from rfl,
    (measurePreserving_eval (fun i => gaussianReal (μ i) (v i)) i).measure_preimage
      hs.nullMeasurableSet]

theorem chebyshev (m : ℝ) (v : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    (gaussianReal m v).real {x | c ≤ |x - m|} ≤ v / c ^ 2 := by
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal m v) (X := id)
    (by exact_mod_cast memLp_id_gaussianReal 2) hc
  rw [variance_id_gaussianReal] at h
  simp only [id_eq, integral_id_gaussianReal] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

theorem symmetric_tail (v : ℝ≥0) (r : ℝ) :
    (gaussianReal 0 v).real (Set.Ioi r) = (gaussianReal 0 v).real (Set.Iio (-r)) := by
  have h := gaussianReal_map_neg (μ := 0) (v := v)
  rw [neg_zero] at h
  conv_lhs => rw [← h]
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
  constructor <;> intro hx <;> linarith

theorem upper_half (v : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) : (gaussianReal 0 v).real (Set.Ioi r) ≤ 1 / 2 := by
  have dis : Disjoint (Set.Iio (-r)) (Set.Ioi r) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have u := measureReal_union (μ := gaussianReal 0 v) dis measurableSet_Ioi
  have le : (gaussianReal 0 v).real (Set.Iio (-r) ∪ Set.Ioi r) ≤ 1 := measureReal_le_one
  have s := symmetric_tail v r
  linarith

def means : Fin 3 → ℝ := ![-1, 0, 1]

def variances : Fin 3 → ℝ≥0 := ![1 / 100, 1000000, 1 / 100]

def middle : Set (Fin 3 → ℝ) := {x | x 1 ∈ Set.Icc (-2) 2}
def upper : Set (Fin 3 → ℝ) := {x | x 1 ∈ Set.Ioi 2}
def stray (i : Fin 3) : Set (Fin 3 → ℝ) := {x | 1 ≤ |x i - means i|}

theorem means_strictMono : StrictMono means := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i <;> norm_num [means]

theorem variances_ne (i : Fin 3) : variances i ≠ 0 := by
  fin_cases i <;> norm_num [variances]

theorem middle_le : (joint means variances).real middle ≤ 1 / 500 := by
  unfold middle
  rw [marginal _ _ 1 measurableSet_Icc]
  have h := HullAntiConcentration.interval_probability (means 1) (v := variances 1)
    (r := 1000) (δ := 2) (by norm_num) (by norm_num [variances]) (by norm_num)
  linarith

theorem upper_le : (joint means variances).real upper ≤ 1 / 2 := by
  unfold upper
  rw [marginal _ _ 1 measurableSet_Ioi, show means 1 = 0 by simp [means]]
  exact upper_half _ (by norm_num)

theorem stray_le (i : Fin 3) (hi : (variances i : ℝ) ≤ 1 / 100) :
    (joint means variances).real (stray i) ≤ 1 / 100 := by
  unfold stray
  change (joint means variances).real {x | x i ∈ {y : ℝ | 1 ≤ |y - means i|}} ≤ _
  rw [marginal _ _ i (measurableSet_le measurable_const (by fun_prop))]
  have h := chebyshev (means i) (variances i) one_pos
  rw [one_pow, div_one] at h
  linarith

theorem stray0 : (joint means variances).real (stray 0) ≤ 1 / 100 :=
  stray_le 0 (by norm_num [variances])

theorem stray2 : (joint means variances).real (stray 2) ≤ 1 / 100 :=
  stray_le 2 (by norm_num [variances])

theorem sorted_cover :
    LineDensity.orderEvent (Equiv.refl (Fin 3)) ⊆ middle ∪ stray 0 ∪ stray 2 := by
  intro x hx
  have h01 : x 0 < x 1 := hx (show (0 : Fin 3) < 1 by decide)
  have h12 : x 1 < x 2 := hx (show (1 : Fin 3) < 2 by decide)
  have m0 : means 0 = -1 := by simp [means]
  have m2 : means 2 = 1 := by simp [means]
  simp only [middle, stray, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, m0, m2]
  rcases lt_or_ge (x 1) (-2) with h | h
  · exact Or.inl (Or.inr (le_abs.mpr (Or.inr (by linarith))))
  · rcases le_or_gt (x 1) 2 with h' | h'
    · exact Or.inl (Or.inl ⟨h, h'⟩)
    · exact Or.inr (le_abs.mpr (Or.inl (by linarith)))

theorem reversed_cover :
    LineDensity.orderEvent (LinePath.reverse (Equiv.refl (Fin 3))) ⊆ stray 0 ∪ stray 2 := by
  intro x hx
  have h20 : x 2 < x 0 := hx (show (0 : Fin 3) < 2 by decide)
  have m0 : means 0 = -1 := by simp [means]
  have m2 : means 2 = 1 := by simp [means]
  simp only [stray, Set.mem_union, Set.mem_ofPred_eq, m0, m2]
  by_contra hc
  push Not at hc
  obtain ⟨c0, c2⟩ := hc
  rw [abs_lt] at c0 c2
  linarith [c0.2, c2.1]

theorem swapped_cover :
    Set.univ ⊆ LineDensity.orderEvent (Equiv.swap (0 : Fin 3) 1) ∪ middle ∪ upper ∪ stray 0 ∪ stray 2 := by
  intro x _
  have m0 : means 0 = -1 := by simp [means]
  have m2 : means 2 = 1 := by simp [means]
  simp only [middle, upper, stray, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioi, m0, m2]
  by_contra hc
  push Not at hc
  obtain ⟨⟨⟨⟨ho, hm⟩, hu⟩, c0⟩, c2⟩ := hc
  rw [abs_lt] at c0 c2
  have h1 : x 1 < -2 := by
    by_contra h
    exact absurd (hm (by linarith)) (by linarith)
  apply ho
  have s0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left _ _
  have s1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := Equiv.swap_apply_right _ _
  have s2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i
  · show x (Equiv.swap (0 : Fin 3) 1 0) < x (Equiv.swap (0 : Fin 3) 1 1)
    rw [s0, s1]; linarith [c0.1]
  · show x (Equiv.swap (0 : Fin 3) 1 1) < x (Equiv.swap (0 : Fin 3) 1 2)
    rw [s1, s2]; linarith [c0.2, c2.1]

theorem sorted_le : orderProbability means variances (Equiv.refl _) ≤ 11 / 500 := by
  have mono := measureReal_mono (μ := joint means variances) sorted_cover
  have u1 := measureReal_union_le (μ := joint means variances) (middle ∪ stray 0) (stray 2)
  have u2 := measureReal_union_le (μ := joint means variances) middle (stray 0)
  unfold orderProbability
  linarith [middle_le, stray0, stray2]

theorem reversed_le :
    orderProbability means variances (LinePath.reverse (Equiv.refl _)) ≤ 1 / 50 := by
  have mono := measureReal_mono (μ := joint means variances) reversed_cover
  have u := measureReal_union_le (μ := joint means variances) (stray 0) (stray 2)
  unfold orderProbability
  linarith [stray0, stray2]

theorem swapped_ge : 239 / 500 ≤ orderProbability means variances (Equiv.swap 0 1) := by
  have mono := measureReal_mono (μ := joint means variances) swapped_cover
  have one : (joint means variances).real Set.univ = 1 := by simp
  rw [one] at mono
  have u1 := measureReal_union_le (μ := joint means variances)
    (LineDensity.orderEvent (Equiv.swap (0 : Fin 3) 1) ∪ middle ∪ upper ∪ stray 0) (stray 2)
  have u2 := measureReal_union_le (μ := joint means variances)
    (LineDensity.orderEvent (Equiv.swap (0 : Fin 3) 1) ∪ middle ∪ upper) (stray 0)
  have u3 := measureReal_union_le (μ := joint means variances)
    (LineDensity.orderEvent (Equiv.swap (0 : Fin 3) 1) ∪ middle) upper
  have u4 := measureReal_union_le (μ := joint means variances)
    (LineDensity.orderEvent (Equiv.swap (0 : Fin 3) 1)) middle
  unfold orderProbability
  linarith [middle_le, upper_le, stray0, stray2]

theorem sorting_fails :
    StrictMono means ∧ (∀ i, variances i ≠ 0) ∧
      orderProbability means variances (Equiv.refl _) <
        orderProbability means variances (Equiv.swap 0 1) ∧
      pathProbability means variances (Equiv.refl _) <
        pathProbability means variances (Equiv.swap 0 1) / 2 := by
  have rev : 0 ≤ orderProbability means variances (LinePath.reverse (Equiv.swap 0 1)) :=
    measureReal_nonneg
  refine ⟨means_strictMono, variances_ne, ?_, ?_⟩
  · linarith [sorted_le, swapped_ge]
  · unfold pathProbability
    linarith [sorted_le, reversed_le, swapped_ge]

theorem pair_fails : ¬ Comparison (means 0) (means 1) (variances 0) (variances 1) := by
  refine fails _ _ (variances_ne 0) (variances_ne 1) fun h => ?_
  have h' := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
  norm_num [variances] at h'

theorem common_contrast {v : ℝ≥0} (hv : v ≠ 0) :
    orderProbability means (fun _ => v) (Equiv.swap 0 1) ≤
      orderProbability means (fun _ => v) (Equiv.refl _) :=
  LinePath.oriented_optimal means means_strictMono.monotone hv _

end MostLikelyDelaunay.Variances

end
