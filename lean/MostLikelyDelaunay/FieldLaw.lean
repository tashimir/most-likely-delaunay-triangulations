-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Pattern

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FieldLaw

open BlockLaw CellTests LocalMeans Pattern

variable {ι : Type*}

noncomputable def factor (μ : Measure ℝ) (g : LinearCycle ι) (s : ι → Bool)
    (i : ι) (z : Shared ι) : ℝ :=
  1 + signOf (s i) * (2 * cdf μ (level g z i) - 1)

noncomputable def normalized [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : LinearCycle ι) (s : ι → Bool) : ℝ :=
  (2 : ℝ)^Fintype.card ι * (cycleNoiseLaw μ ι).real (g.positive ⁻¹' {s})

theorem factor_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι)
    (s : ι → Bool) (i : ι) (z : Shared ι) : 0 ≤ factor μ g s i z := by
  have h := cdf_mem_unit μ (level g z i)
  cases e : s i <;> simp [factor, signOf, e] <;> linarith

theorem factor_le_two (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι)
    (s : ι → Bool) (i : ι) (z : Shared ι) : factor μ g s i z ≤ 2 := by
  have h := cdf_mem_unit μ (level g z i)
  cases e : s i <;> simp [factor, signOf, e] <;> linarith

theorem measurable_factor (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι)
    (s : ι → Bool) (i : ι) : Measurable (factor μ g s i) := by
  have hl : Measurable (fun z : Shared ι => level g z i) := by unfold level; fun_prop
  exact measurable_const.add (measurable_const.mul ((measurable_const.mul
    ((measurable_cdf μ).comp hl)).sub measurable_const))

theorem integrable_factors [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι)
    (s : ι → Bool) (S : Finset ι) :
    Integrable (fun z => ∏ i ∈ S, factor μ g s i z) (sharedLaw μ) := by
  apply (integrable_const ((2 : ℝ)^S.card)).mono'
    (Finset.measurable_fun_prod _ (fun i _ => measurable_factor μ g s i)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => factor_nonneg μ g s i z)]
  simpa using Finset.prod_le_prod₀ (s := S) (g := fun _ => (2:ℝ))
    (fun i _ => factor_nonneg μ g s i z) (fun i _ => factor_le_two μ g s i z)

private noncomputable def hit (v : Bool) (d x : ℝ) : ℝ :=
  if (if x < d then true else false) = v then 1 else 0

private theorem mean_hit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (v : Bool) (d : ℝ) : 2 * (∫ x, hit v d x ∂μ) = 1 + signOf v * (2*cdf μ d-1) := by
  rw [← integral_cell_eq_cdf μ d, ← integral_const_mul]
  have hi : Integrable (fun x => Bridge.testSign (d-x)) μ :=
    (integrable_const (1:ℝ)).mono' ((measurable_testSign.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_testSign_le_one _)
  rw [← integral_const_mul]
  calc
    _ = ∫ x, 1 + signOf v * Bridge.testSign (d-x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [μ.ae_ne d] with x hx
      rcases lt_or_gt_of_ne hx with h|h <;> cases v <;>
        norm_num [hit, signOf, Bridge.testSign, h, not_lt.mpr h.le, sub_pos, sub_neg]
    _ = _ := by rw [integral_add (integrable_const (1:ℝ)) (hi.const_mul (signOf v))]; simp

theorem normalized_eq_integral [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : LinearCycle ι) (s : ι → Bool) :
    normalized μ g s = ∫ z, ∏ i, factor μ g s i z ∂sharedLaw μ := by
  classical
  let E := g.positive ⁻¹' {s}
  have hm : MeasurableSet E := (measurable_pi_iff.mpr g.measurable_positive) (MeasurableSet.singleton s)
  let f (i : ι) (p : Shared ι × ℝ) : ℝ := hit (s i) (level g p.1 i) p.2
  have hfm (i : ι) : Measurable (f i) := by
    have hl : Measurable (fun p : Shared ι × ℝ => level g p.1 i) := by unfold level; fun_prop
    have hb : Measurable (fun p : Shared ι × ℝ => if p.2 < level g p.1 i then true else false) :=
      Measurable.ite (measurableSet_lt measurable_snd hl) measurable_const measurable_const
    exact Measurable.ite ((measurableSet_eq_fun hb measurable_const)) measurable_const measurable_const
  have hfb (i : ι) (p) : ‖f i p‖ ≤ 1 := by dsimp [f,hit]; split_ifs <;> simp
  have he (x : CycleNoise ι) :
      E.indicator (1 : CycleNoise ι → ℝ) x = ∏ i, f i (x.1, x.2 i) := by
    have hi (i : ι) : f i (x.1, x.2 i) = if g.positive x i = s i then 1 else 0 := by
      unfold f hit LinearCycle.positive
      have hv : g.value x i = level g x.1 i - x.2 i := (level_sub_private g x.1 x.2 i).symm
      simp only [hv, sub_pos]
    simp_rw [hi]
    by_cases h : g.positive x = s
    · simp [E, h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      have hz := Finset.prod_eq_zero (s := Finset.univ) (f := fun j => if g.positive x j = s j then (1:ℝ) else 0) (Finset.mem_univ i)
        (show (if g.positive x i = s i then (1:ℝ) else 0) = 0 by simp [hi])
      simp [E, h, hz]
  unfold normalized
  change (2:ℝ)^Fintype.card ι * (cycleNoiseLaw μ ι).real E = _
  rw [← integral_indicator_one hm]
  simp_rw [he]
  change (2:ℝ)^Fintype.card ι * (∫ z : Shared ι × (ι → ℝ), ∏ i, f i (z.1, z.2 i) ∂(sharedLaw μ).prod (Measure.pi fun _ : ι => μ)) = _
  rw [Fiber.moment_eq_integral_responses (sharedLaw (ι := ι) μ) (fun _ : ι => μ) Finset.univ f hfm hfb,
    ← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  change (2:ℝ)^Fintype.card ι * (∏ i, ∫ x, hit (s i) (level g z i) x ∂μ) = _
  have hc : (2:ℝ)^Fintype.card ι = ∏ _ : ι, (2:ℝ) := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  exact fun i _ => mean_hit μ (s i) (level g z i)

end MostLikelyDelaunay.FieldLaw
