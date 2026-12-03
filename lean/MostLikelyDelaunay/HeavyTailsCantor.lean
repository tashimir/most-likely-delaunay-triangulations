-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.HeavyTailsCantor

noncomputable def digit (k : ℕ) (v : ℝ) : ℝ := if 1 / 2 ≤ Int.fract (2 ^ k * v) then 1 else 0

noncomputable def ternary (v : ℝ) : ℝ := ∑' k : ℕ, 2 * digit k v * (1 / 3) ^ (k + 1)

noncomputable def cantorLaw : Measure ℝ := (volume.restrict (Ico (0:ℝ) 1)).map ternary

theorem digit_cases (k : ℕ) (v : ℝ) : digit k v = 0 ∨ digit k v = 1 := by
  unfold digit; split_ifs <;> simp

theorem digit_nonneg (k : ℕ) (v : ℝ) : 0 ≤ digit k v := by
  rcases digit_cases k v with h | h <;> simp [h]

theorem digit_le_one (k : ℕ) (v : ℝ) : digit k v ≤ 1 := by
  rcases digit_cases k v with h | h <;> simp [h]

private theorem term_nonneg (k : ℕ) (v : ℝ) : 0 ≤ 2 * digit k v * (1 / 3 : ℝ) ^ (k + 1) :=
  mul_nonneg (mul_nonneg (by norm_num) (digit_nonneg k v)) (by positivity)

private theorem term_le (k : ℕ) (v : ℝ) :
    2 * digit k v * (1 / 3 : ℝ) ^ (k + 1) ≤ 2 / 3 * (1 / 3) ^ k := by
  have h := digit_le_one k v
  have hp : (0:ℝ) < (1 / 3) ^ k := by positivity
  rw [pow_succ]
  nlinarith

private theorem summable_bound : Summable (fun k : ℕ => 2 / 3 * (1 / 3 : ℝ) ^ k) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem summable_term (v : ℝ) : Summable (fun k : ℕ => 2 * digit k v * (1 / 3 : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le (term_nonneg · v) (term_le · v) summable_bound

theorem ternary_nonneg (v : ℝ) : 0 ≤ ternary v := tsum_nonneg (term_nonneg · v)

theorem ternary_le_one (v : ℝ) : ternary v ≤ 1 := by
  have h := Summable.tsum_le_tsum (term_le · v) (summable_term v) summable_bound
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  unfold ternary
  linarith [show (2:ℝ) / 3 * (1 - 1 / 3)⁻¹ = 1 by norm_num]

theorem digit_succ (k : ℕ) (v : ℝ) : digit (k + 1) v = digit k (2 * v) := by
  unfold digit; rw [pow_succ, mul_assoc]

theorem digit_add_one (k : ℕ) (v : ℝ) : digit k (v + 1) = digit k v := by
  unfold digit
  have : (2:ℝ) ^ k * (v + 1) = 2 ^ k * v + ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
  rw [this, Int.fract_add_natCast]

theorem ternary_add_one (v : ℝ) : ternary (v + 1) = ternary v := by
  unfold ternary; simp_rw [digit_add_one]

theorem ternary_eq (v : ℝ) : ternary v = 2 * digit 0 v / 3 + ternary (2 * v) / 3 := by
  have e : ∀ k : ℕ, 2 * digit (k + 1) v * (1 / 3 : ℝ) ^ (k + 1 + 1) =
      1 / 3 * (2 * digit k (2 * v) * (1 / 3) ^ (k + 1)) := by
    intro k; rw [digit_succ]; ring
  unfold ternary
  rw [(summable_term v).tsum_eq_zero_add]
  simp_rw [e]
  rw [tsum_mul_left]
  ring

theorem digit_zero_of_lt {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1 / 2) : digit 0 v = 0 := by
  unfold digit
  rw [pow_zero, one_mul, Int.fract_eq_self.2 ⟨h0, by linarith⟩, ite_eq_right (not_le.2 h1)]

theorem digit_zero_of_ge {v : ℝ} (h0 : 1 / 2 ≤ v) (h1 : v < 1) : digit 0 v = 1 := by
  unfold digit
  rw [pow_zero, one_mul, Int.fract_eq_self.2 ⟨by linarith, h1⟩, ite_eq_left h0]

theorem ternary_lower {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1 / 2) : ternary v = ternary (2 * v) / 3 := by
  rw [ternary_eq, digit_zero_of_lt h0 h1]; ring

theorem ternary_upper {v : ℝ} (h0 : 1 / 2 ≤ v) (h1 : v < 1) :
    ternary v = (ternary (2 * v + -1) + 2) / 3 := by
  have e : ternary (2 * v) = ternary (2 * v + -1) := by
    rw [← ternary_add_one (2 * v + -1)]; congr 1; ring
  rw [ternary_eq, digit_zero_of_ge h0 h1, e]; ring

theorem measurable_fract' : Measurable (fun x : ℝ => Int.fract x) := by
  have h : Measurable (fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ)) :=
    Monotone.measurable (fun _ _ h => Int.cast_le.2 (Int.floor_mono h))
  have e : (fun x : ℝ => Int.fract x) = fun x => x - ((⌊x⌋ : ℤ) : ℝ) := rfl
  rw [e]; exact measurable_id.sub h

theorem measurable_digit (k : ℕ) : Measurable (digit k) := by
  unfold digit
  exact Measurable.ite (measurableSet_le measurable_const (measurable_fract'.comp (measurable_const_mul _)))
    measurable_const measurable_const

theorem measurable_ternary : Measurable ternary := by
  have hpart : ∀ n, Measurable (fun v => ∑ k ∈ Finset.range n, 2 * digit k v * (1 / 3 : ℝ) ^ (k + 1)) :=
    fun n => Finset.measurable_sum _ (fun k _ => ((measurable_digit k).const_mul 2).mul_const _)
  exact measurable_of_tendsto_metrizable hpart
    (tendsto_pi_nhds.2 fun v => (summable_term v).hasSum.tendsto_sum_nat)

instance isProbability : IsProbabilityMeasure cantorLaw := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_ternary.aemeasurable).2 this

theorem cantorLaw_apply {A : Set ℝ} (hA : MeasurableSet A) :
    cantorLaw A = volume (ternary ⁻¹' A ∩ Ico 0 1) := by
  rw [cantorLaw, Measure.map_apply measurable_ternary hA, Measure.restrict_apply (measurable_ternary hA)]

theorem support : cantorLaw (Icc 0 1)ᶜ = 0 := by
  rw [cantorLaw_apply measurableSet_Icc.compl]
  have : ternary ⁻¹' (Icc 0 1)ᶜ = ∅ := by
    ext v; simp [ternary_nonneg v, ternary_le_one v]
  rw [this, empty_inter, measure_empty]

theorem self_similar {A : Set ℝ} (hA : MeasurableSet A) :
    cantorLaw A = ENNReal.ofReal (1 / 2) * cantorLaw {x | x / 3 ∈ A} +
      ENNReal.ofReal (1 / 2) * cantorLaw {x | (x + 2) / 3 ∈ A} := by
  have m1 : MeasurableSet {x : ℝ | x / 3 ∈ A} := (measurable_id.div_const 3) hA
  have m2 : MeasurableSet {x : ℝ | (x + 2) / 3 ∈ A} := ((measurable_id.add_const 2).div_const 3) hA
  have mA := measurable_ternary hA
  rw [cantorLaw_apply hA, cantorLaw_apply m1, cantorLaw_apply m2]
  have split : ternary ⁻¹' A ∩ Ico 0 1 =
      (ternary ⁻¹' A ∩ Ico 0 (1 / 2)) ∪ (ternary ⁻¹' A ∩ Ico (1 / 2) 1) := by
    rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
  have disj : Disjoint (ternary ⁻¹' A ∩ Ico 0 (1 / 2)) (ternary ⁻¹' A ∩ Ico (1 / 2) 1) :=
    Ico_disjoint_Ico_same.mono inter_subset_right inter_subset_right
  have e1 : ternary ⁻¹' A ∩ Ico 0 (1 / 2) =
      (fun x => 2 * x) ⁻¹' (ternary ⁻¹' {x | x / 3 ∈ A} ∩ Ico 0 1) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨h, h0, h1⟩
      rw [ternary_lower h0 h1] at h
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h0, h1⟩
      have h0' : 0 ≤ v := by linarith
      have h1' : v < 1 / 2 := by linarith
      rw [ternary_lower h0' h1']
      exact ⟨h, h0', h1'⟩
  have e2 : ternary ⁻¹' A ∩ Ico (1 / 2) 1 =
      (fun x => 2 * x) ⁻¹' ((fun x => x + -1) ⁻¹' (ternary ⁻¹' {x | (x + 2) / 3 ∈ A} ∩ Ico 0 1)) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨h, h0, h1⟩
      rw [ternary_upper h0 h1] at h
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h0, h1⟩
      have h0' : 1 / 2 ≤ v := by linarith
      have h1' : v < 1 := by linarith
      rw [ternary_upper h0' h1']
      exact ⟨h, h0', h1'⟩
  rw [split, measure_union disj (mA.inter measurableSet_Ico), e1, e2,
    Real.volume_preimage_mul_left (by norm_num), Real.volume_preimage_mul_left (by norm_num),
    measure_preimage_add_right]
  norm_num

def level : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => {x | 3 * x ∈ level n} ∪ {x | 3 * x + -2 ∈ level n}

theorem measurableSet_level (n : ℕ) : MeasurableSet (level n) := by
  induction n with
  | zero => exact measurableSet_Icc
  | succ n ih => exact ((measurable_const_mul 3) ih).union (((measurable_const_mul 3).add_const (-2)) ih)

theorem ternary_mem_level (n : ℕ) (v : ℝ) : ternary v ∈ level n := by
  induction n generalizing v with
  | zero => exact ⟨ternary_nonneg v, ternary_le_one v⟩
  | succ n ih =>
    have e := ternary_eq v
    rcases digit_cases 0 v with h | h
    · left
      show 3 * ternary v ∈ level n
      rw [e, h]; convert ih (2 * v) using 1; ring
    · right
      show 3 * ternary v + -2 ∈ level n
      rw [e, h]; convert ih (2 * v) using 1; ring

theorem volume_level (n : ℕ) : volume (level n) ≤ ENNReal.ofReal ((2 / 3) ^ n) := by
  induction n with
  | zero => simp [level, Real.volume_Icc]
  | succ n ih =>
    have h1 : volume {x : ℝ | 3 * x ∈ level n} = ENNReal.ofReal (1 / 3) * volume (level n) := by
      have := Real.volume_preimage_mul_left (show (3:ℝ) ≠ 0 by norm_num) (level n)
      rw [show {x : ℝ | 3 * x ∈ level n} = (fun x => 3 * x) ⁻¹' level n from rfl, this]; norm_num
    have h2 : volume {x : ℝ | 3 * x + -2 ∈ level n} = ENNReal.ofReal (1 / 3) * volume (level n) := by
      rw [show {x : ℝ | 3 * x + -2 ∈ level n} = (fun x => 3 * x) ⁻¹' ((fun y => y + -2) ⁻¹' level n) from rfl,
        Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
      norm_num
    calc volume (level (n + 1))
        ≤ volume {x : ℝ | 3 * x ∈ level n} + volume {x : ℝ | 3 * x + -2 ∈ level n} := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 3) * volume (level n) + ENNReal.ofReal (1 / 3) * volume (level n) := by
          rw [h1, h2]
      _ ≤ ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3) ^ n) +
            ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3) ^ n) := by gcongr
      _ = ENNReal.ofReal ((2 / 3) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

def cantorSet : Set ℝ := ⋂ n, level n

theorem measurableSet_cantorSet : MeasurableSet cantorSet := MeasurableSet.iInter measurableSet_level

theorem volume_cantorSet : volume cantorSet = 0 := by
  have h : ∀ n, volume cantorSet ≤ ENNReal.ofReal ((2 / 3) ^ n) :=
    fun n => (measure_mono (iInter_subset _ n)).trans (volume_level n)
  have t : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact le_antisymm (ge_of_tendsto' t h) zero_le

theorem cantorLaw_compl : cantorLaw cantorSetᶜ = 0 := by
  rw [cantorLaw_apply measurableSet_cantorSet.compl]
  have : ternary ⁻¹' cantorSetᶜ = ∅ := by
    ext v
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact mem_iInter.2 fun n => ternary_mem_level n v
  rw [this, empty_inter, measure_empty]

theorem mass_Ioc (j : ℕ) (a : ℝ) :
    cantorLaw (Ioc a (a + (1 / 3) ^ j)) ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
  induction j generalizing a with
  | zero => simp only [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  | succ j ih =>
    rw [self_similar measurableSet_Ioc]
    have hj : (1 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have split : ENNReal.ofReal ((1 / 2) ^ (j + 1)) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 / 2) ^ j) := by
      rw [← ENNReal.ofReal_mul (by norm_num), pow_succ, mul_comm]
    have sub1 : {x : ℝ | x / 3 ∈ Ioc a (a + (1 / 3) ^ (j + 1))} ⊆ Ioc (3 * a) (3 * a + (1 / 3) ^ j) := by
      rintro x ⟨h1, h2⟩
      rw [pow_succ] at h2
      exact ⟨by linarith, by linarith⟩
    have sub2 : {x : ℝ | (x + 2) / 3 ∈ Ioc a (a + (1 / 3) ^ (j + 1))} ⊆
        Ioc (3 * a - 2) (3 * a - 2 + (1 / 3) ^ j) := by
      rintro x ⟨h1, h2⟩
      rw [pow_succ] at h2
      exact ⟨by linarith, by linarith⟩
    rw [split]
    rcases lt_or_ge (3 * a) 1 with ha | ha
    · have z2 : cantorLaw {x : ℝ | (x + 2) / 3 ∈ Ioc a (a + (1 / 3) ^ (j + 1))} = 0 := by
        refine measure_mono_null (fun x hx => ?_) support
        have := (sub2 hx).2
        simp only [mem_compl_iff, mem_Icc, not_and, not_le]
        intro h0; exfalso; linarith
      rw [z2, mul_zero, add_zero]
      gcongr
      exact (measure_mono sub1).trans (ih (3 * a))
    · have z1 : cantorLaw {x : ℝ | x / 3 ∈ Ioc a (a + (1 / 3) ^ (j + 1))} = 0 := by
        refine measure_mono_null (fun x hx => ?_) support
        have := (sub1 hx).1
        simp only [mem_compl_iff, mem_Icc, not_and, not_le]
        intro _; linarith
      rw [z1, mul_zero, zero_add]
      gcongr
      exact (measure_mono sub2).trans (ih (3 * a - 2))

noncomputable def alpha : ℝ := Real.log 2 / Real.log 3

theorem half_lt_alpha : 1 / 2 < alpha := by
  unfold alpha
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h3]
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

theorem third_rpow_alpha : (1 / 3 : ℝ) ^ alpha = 1 / 2 := by
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), alpha, one_div, Real.log_inv,
    show -Real.log 3 * (Real.log 2 / Real.log 3) = -Real.log 2 by field_simp, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

theorem mass_Icc_le {a h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    cantorLaw (Icc a (a + h)) ≤ ENNReal.ofReal (4 * h ^ alpha) := by
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (one_le_one_div h0 h1) (by norm_num : (1:ℝ) < 3)
  have hu : h ≤ (1 / 3 : ℝ) ^ j := by
    rw [one_div_pow, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ h0).1 hj1; linarith
  have hl : (1 / 3 : ℝ) ^ (j + 1) < h := by
    rw [one_div_pow, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ h0).1 hj2; linarith
  have hp : (0:ℝ) < (1 / 3) ^ j := by positivity
  have cover : Icc a (a + h) ⊆ Ioc (a - (1 / 3) ^ j) (a - (1 / 3) ^ j + (1 / 3) ^ j) ∪
      Ioc a (a + (1 / 3) ^ j) := by
    rintro x ⟨hx1, hx2⟩
    rcases eq_or_lt_of_le hx1 with e | lt
    · left; subst e; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨lt, by linarith⟩
  have key : 2 * (1 / 2 : ℝ) ^ j ≤ 4 * h ^ alpha := by
    have e : ((1 / 3 : ℝ) ^ (j + 1)) ^ alpha = (1 / 2) ^ (j + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        third_rpow_alpha, Real.rpow_natCast]
    have m := Real.rpow_le_rpow (by positivity) hl.le (by linarith [half_lt_alpha] : (0:ℝ) ≤ alpha)
    rw [e, pow_succ] at m
    linarith
  calc cantorLaw (Icc a (a + h))
      ≤ cantorLaw (Ioc (a - (1 / 3) ^ j) (a - (1 / 3) ^ j + (1 / 3) ^ j)) + cantorLaw (Ioc a (a + (1 / 3) ^ j)) :=
        (measure_mono cover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((1 / 2) ^ j) + ENNReal.ofReal ((1 / 2) ^ j) := add_le_add (mass_Ioc j _) (mass_Ioc j a)
    _ = ENNReal.ofReal (2 * (1 / 2) ^ j) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    _ ≤ ENNReal.ofReal (4 * h ^ alpha) := ENNReal.ofReal_le_ofReal key

noncomputable def invSqrt (a x : ℝ) : ℝ≥0∞ := if a < x then ENNReal.ofReal (1 / Real.sqrt (x - a)) else 0

theorem measurable_invSqrt : Measurable (fun p : ℝ × ℝ => invSqrt p.1 p.2) := by
  unfold invSqrt
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

private theorem shell {a x : ℝ} (hx : a < x) (h1 : x - a ≤ 1) :
    ∃ j : ℕ, x ∈ Ioc (a + (1 / 3) ^ (j + 1)) (a + (1 / 3) ^ (j + 1) + (1 / 3) ^ j) ∧
      1 / Real.sqrt (x - a) ≤ (7 / 4) ^ (j + 1) := by
  have hd : 0 < x - a := by linarith
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (one_le_one_div hd h1) (by norm_num : (1:ℝ) < 3)
  have hu : x - a ≤ (1 / 3 : ℝ) ^ j := by
    rw [one_div_pow, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hd).1 hj1; linarith
  have hl : (1 / 3 : ℝ) ^ (j + 1) < x - a := by
    rw [one_div_pow, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hd).1 hj2; linarith
  have hq : (0:ℝ) < (1 / 3) ^ (j + 1) := by positivity
  refine ⟨j, ⟨by linarith, by linarith⟩, ?_⟩
  have hp : (0:ℝ) < (4 / 7) ^ (j + 1) := by positivity
  have h47 : (4 / 7 : ℝ) ^ (j + 1) ≤ Real.sqrt (x - a) := by
    rw [← Real.sqrt_sq hp.le]
    apply Real.sqrt_le_sqrt
    calc ((4 / 7 : ℝ) ^ (j + 1)) ^ 2 = (16 / 49) ^ (j + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (1 / 3) ^ (j + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ x - a := hl.le
  calc 1 / Real.sqrt (x - a) ≤ 1 / (4 / 7) ^ (j + 1) := one_div_le_one_div_of_le hp h47
    _ = (7 / 4) ^ (j + 1) := by rw [one_div, ← inv_pow]; norm_num

theorem lintegral_invSqrt_le (a : ℝ) : ∫⁻ x, invSqrt a x ∂cantorLaw ≤ ENNReal.ofReal 15 := by
  set S : ℕ → Set ℝ := fun j => Ioc (a + (1 / 3) ^ (j + 1)) (a + (1 / 3) ^ (j + 1) + (1 / 3) ^ j) with hS
  have pointwise : ∀ x, invSqrt a x ≤
      1 + ∑' j, (S j).indicator (fun _ => ENNReal.ofReal ((7 / 4) ^ (j + 1))) x := by
    intro x
    unfold invSqrt
    split_ifs with hx
    · rcases le_or_gt (x - a) 1 with h1 | h1
      · obtain ⟨j, hjS, hjb⟩ := shell hx h1
        calc ENNReal.ofReal (1 / Real.sqrt (x - a)) ≤ ENNReal.ofReal ((7 / 4) ^ (j + 1)) :=
              ENNReal.ofReal_le_ofReal hjb
          _ = (S j).indicator (fun _ => ENNReal.ofReal ((7 / 4) ^ (j + 1))) x :=
              (indicator_of_mem hjS (fun _ => ENNReal.ofReal ((7 / 4 : ℝ) ^ (j + 1)))).symm
          _ ≤ ∑' j, (S j).indicator (fun _ => ENNReal.ofReal ((7 / 4) ^ (j + 1))) x :=
              ENNReal.le_tsum (f := fun j => (S j).indicator (fun _ => ENNReal.ofReal ((7 / 4) ^ (j + 1))) x) j
          _ ≤ _ := le_add_self
      · have hs : 1 ≤ Real.sqrt (x - a) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1.le
        have : 1 / Real.sqrt (x - a) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs
        exact (ENNReal.ofReal_le_ofReal this).trans (by rw [ENNReal.ofReal_one]; exact le_self_add)
    · exact zero_le
  have hsum : Summable (fun j : ℕ => (7 / 4 : ℝ) * (7 / 8) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have e : ∀ j : ℕ, ENNReal.ofReal ((7 / 4 : ℝ) ^ (j + 1)) * ENNReal.ofReal ((1 / 2) ^ j) =
      ENNReal.ofReal ((7 / 4) * (7 / 8) ^ j) := by
    intro j
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc (7 / 4 : ℝ) ^ (j + 1) * (1 / 2) ^ j = (7 / 4) * ((7 / 4) ^ j * (1 / 2) ^ j) := by ring
      _ = (7 / 4) * (7 / 8) ^ j := by rw [← mul_pow]; norm_num
  calc ∫⁻ x, invSqrt a x ∂cantorLaw
      ≤ ∫⁻ x, (1 + ∑' j, (S j).indicator (fun _ => ENNReal.ofReal ((7 / 4) ^ (j + 1))) x) ∂cantorLaw :=
        lintegral_mono pointwise
    _ = 1 + ∑' j, ENNReal.ofReal ((7 / 4) ^ (j + 1)) * cantorLaw (S j) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_tsum (fun j => (measurable_const.indicator measurableSet_Ioc).aemeasurable)]
        simp_rw [lintegral_indicator_const measurableSet_Ioc]
        rfl
    _ ≤ 1 + ∑' j, ENNReal.ofReal ((7 / 4) ^ (j + 1)) * ENNReal.ofReal ((1 / 2) ^ j) := by
        gcongr with j
        exact mass_Ioc j _
    _ = ENNReal.ofReal 15 := by
        simp_rw [e]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

end MostLikelyDelaunay.HeavyTailsCantor
