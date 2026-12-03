-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.CycleRemainder
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory

namespace MostLikelyDelaunay.CycleCoefficient

noncomputable def below (μ : Measure ℝ) (a c y : ℝ) : ℝ :=
  ((μ.prod μ).prod μ).real {r : (ℝ × ℝ) × ℝ | r.2 - a*r.1.1 - c*r.1.2 < y}

noncomputable def kappa (μ : Measure ℝ) (ap a b c : ℝ) : ℝ :=
  4 * ∫ u, (LocalMeans.cdf μ (ap*u) - 1/2) * (below μ a c (b*u) - 1/2) ∂μ

theorem below_eq_average (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a c y : ℝ) :
    below μ a c y = ∫ r : ℝ × ℝ, LocalMeans.cdf μ (a*r.1 + y + c*r.2) ∂μ.prod μ := by
  let S := {r : (ℝ × ℝ) × ℝ | r.2 - a*r.1.1 - c*r.1.2 < y}
  have hm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hi : Integrable (S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ)) ((μ.prod μ).prod μ) :=
    (integrable_const (1 : ℝ)).indicator hm
  change ((μ.prod μ).prod μ).real S = _
  rw [← integral_indicator_one hm, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with r
  let d := a*r.1+y+c*r.2
  calc
    _ = ∫ q, (Set.Iio d).indicator (1 : ℝ → ℝ) q ∂μ := by
      apply integral_congr_ae
      filter_upwards with q
      have h : (r,q) ∈ S ↔ q ∈ Set.Iio d := by
        change q - a*r.1 - c*r.2 < y ↔ q < a*r.1+y+c*r.2
        constructor <;> intro h <;> linarith
      by_cases hq : q ∈ Set.Iio d
      · simp [Set.indicator_of_mem, hq, h.mpr hq]
      · simp [Set.indicator_of_notMem, hq, mt h.mp hq]
    _ = μ.real (Set.Iio d) := integral_indicator_one measurableSet_Iio
    _ = LocalMeans.cdf μ d := measureReal_congr Iio_ae_eq_Iic

private noncomputable def center (μ : Measure ℝ) (d : ℝ) := 2 * LocalMeans.cdf μ d - 1

private theorem meas_center (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (center μ) :=
  (measurable_const.mul (LocalMeans.measurable_cdf μ)).sub measurable_const

private theorem norm_center (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : ‖center μ x‖ ≤ 1 := by
  obtain ⟨h0,h1⟩ := LocalMeans.cdf_mem_unit μ x
  rw [Real.norm_eq_abs, abs_le]
  unfold center
  constructor <;> linarith

private theorem int_center {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) :
    Integrable (fun v => center μ (f v)) ν :=
  (integrable_const (1 : ℝ)).mono' ((meas_center μ).comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => norm_center μ (f v))

private theorem center_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ) :
    (∫ x, center μ (a*x) ∂μ) = 0 := by
  let f := fun x => center μ (a*x)
  have hf : Measurable f := (meas_center μ).comp (by fun_prop)
  have h : (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ := by
    calc
      _ = ∫ x, f x ∂μ.map (fun x => -x) :=
        (integral_map hsym.measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hsym.map_eq]
  have he (x : ℝ) : f (-x) = - f x := by
    unfold f center
    rw [mul_neg, Parity.cdf_neg μ hsym]
    ring
  simp_rw [he] at h
  rw [integral_neg] at h
  change (∫ x, f x ∂μ) = 0
  linarith

private noncomputable def kernel (μ : Measure ℝ) (ap a b c : ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (center μ (a*w.2.1 + b*w.1 + c*w.2.2) - center μ (a*w.2.1)) * center μ (ap*w.1)

private theorem meas_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] (ap a b c : ℝ) :
    Measurable (kernel μ ap a b c) := by
  apply Measurable.mul
  · apply Measurable.sub <;> exact (meas_center μ).comp (by fun_prop)
  · exact (meas_center μ).comp (by fun_prop)

private theorem kernel_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (ap a b c : ℝ) :
    (∫ w, kernel μ ap a b c w ∂μ.prod (μ.prod μ)) = kappa μ ap a b c := by
  have hi : Integrable (kernel μ ap a b c) (μ.prod (μ.prod μ)) := by
    apply (integrable_const (2 : ℝ)).mono' (meas_kernel μ ap a b c).aestronglyMeasurable
    filter_upwards with w
    unfold kernel
    rw [norm_mul]
    have h₁ := norm_center μ (a*w.2.1 + b*w.1 + c*w.2.2)
    have h₂ := norm_center μ (a*w.2.1)
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_center μ _)).trans
      ((norm_sub_le _ _).trans (by linarith only [h₁,h₂]))
  unfold kappa
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  let d := fun r : ℝ × ℝ => a*r.1 + b*u + c*r.2
  have hm : Measurable d := by dsimp [d]; fun_prop
  have hF : Integrable (fun r => LocalMeans.cdf μ (d r)) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ((LocalMeans.measurable_cdf μ).comp hm).aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (LocalMeans.cdf_mem_unit μ _).1]
    exact (LocalMeans.cdf_mem_unit μ _).2
  have hcorrect : (∫ r : ℝ × ℝ, center μ (d r) ∂μ.prod μ) = 2*below μ a c (b*u)-1 := by
    unfold center
    rw [integral_sub (hF.const_mul 2) (integrable_const _), integral_const_mul, below_eq_average]
    simp [d]
  have hbase : (∫ r : ℝ × ℝ, center μ (a*r.1) ∂μ.prod μ) = 0 := by
    rw [integral_fun_fst (fun x => center μ (a*x)), center_zero μ hsym a]
    simp
  change (∫ r : ℝ × ℝ, (center μ (d r) - center μ (a*r.1)) * center μ (ap*u) ∂μ.prod μ) = _
  rw [integral_mul_const, integral_sub (int_center _ μ d hm)
    (int_center _ μ (fun r : ℝ × ℝ => a*r.1) (by fun_prop)), hcorrect, hbase]
  unfold center
  ring

theorem singleton_term_eq_kappa {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : CellTests.LinearCycle ι) (h : BlockLaw.Bridges ι β) (q : ι)
    (hne : g.predecessor q ≠ q) (hθ : g.field q = 0) :
    Selection.termMean μ g h {q} {g.predecessor q} ∅ =
      kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q) := by
  let p := g.predecessor q
  let π := Measure.pi fun _ : ι => μ
  let pr := fun z : BlockLaw.Shared ι => (z.1 p,(z.1 q,z.2 q))
  have hind := iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ (y : ℝ) => y) (fun _ => aemeasurable_id)
  have hu : MeasurePreserving (fun w : ι → ℝ => (w p,w q)) π (μ.prod μ) := by
    refine ⟨(measurable_pi_apply p).prodMk (measurable_pi_apply q), ?_⟩
    have hmap := (hind.indepFun (i := p) (j := q) hne).map_prod_eq_prod_map_map
      (measurable_pi_apply p).aemeasurable (measurable_pi_apply q).aemeasurable
    simpa only [(measurePreserving_eval (fun _ : ι => μ) _).map_eq] using hmap
  have hpr : MeasurePreserving pr (BlockLaw.sharedLaw μ) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp (hu.prod (measurePreserving_eval (fun _ : ι => μ) q))
  let f := kernel μ (g.a p) (g.a q) (g.b q) (g.c q)
  calc
    _ = ∫ z, f (pr z) ∂BlockLaw.sharedLaw μ := by
      unfold Selection.termMean BridgeTerms.term
      simp [BridgeTerms.correction, BridgeTerms.mainPart, hθ, f, pr, p, kernel, center]
    _ = ∫ y, f y ∂μ.prod (μ.prod μ) := by
      rw [← hpr.map_eq, integral_map hpr.measurable.aemeasurable (meas_kernel μ _ _ _ _).aestronglyMeasurable]
    _ = _ := kernel_mean μ hsym _ _ _ _

end MostLikelyDelaunay.CycleCoefficient
