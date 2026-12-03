-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.BlockLaw
import MostLikelyDelaunay.Parity

open MeasureTheory

namespace MostLikelyDelaunay.FieldResponse

open BlockLaw CellTests LocalMeans Bridge
variable {ι : Type*}

def base (g : LinearCycle ι) (d : ι) (z : Shared ι) : ℝ :=
  g.a d * z.1 d + g.b d * z.1 (g.predecessor d) + g.c d * z.2 d

noncomputable def window (μ : Measure ℝ) (g : LinearCycle ι) (d : ι) (θ : ℝ)
    (z : Shared ι) : ℝ :=
  cdf μ (base g d z + θ) - cdf μ (base g d z - θ)

theorem measurable_window (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι)
    (d : ι) (θ : ℝ) : Measurable (window μ g d θ) := by
  unfold window base
  apply Measurable.sub <;> apply (measurable_cdf μ).comp <;> fun_prop

theorem window_bound (μ : Measure ℝ) (g : LinearCycle ι) (d : ι) (θ : ℝ) {G : ℝ}
    (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|) (z : Shared ι) :
    |window μ g d θ z| ≤ 2 * G * |θ| := by
  apply (hLip _ _).trans_eq
  rw [show base g d z + θ - (base g d z - θ) = 2*θ by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem window_local (μ : Measure ℝ) (g : LinearCycle ι) (d : ι) (θ : ℝ)
    (z z' : Shared ι) (h₁ : z.1 d = z'.1 d) (h₂ : z.1 (g.predecessor d) = z'.1 (g.predecessor d))
    (h₃ : z.2 d = z'.2 d) : window μ g d θ z = window μ g d θ z' := by
  simp only [window, base, h₁, h₂, h₃]

theorem window_even (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ)
    (g : LinearCycle ι) (d : ι) (θ : ℝ) (z : Shared ι) :
    window μ g d θ (-z.1, -z.2) = window μ g d θ z := by
  have h : base g d (-z.1,-z.2) = -base g d z := by
    simp only [base, Pi.neg_apply]
    ring
  unfold window
  rw [h, show -base g d z + θ = -(base g d z - θ) by ring,
    show -base g d z - θ = -(base g d z + θ) by ring, Parity.cdf_neg μ hsym, Parity.cdf_neg μ hsym]
  ring

variable [Fintype ι]

noncomputable def bias (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι) (d : ι) (θ : ℝ) : ℝ :=
  ∫ x : CycleNoise ι, testSign (base g d x.1 - x.2 d + θ) ∂cycleNoiseLaw μ ι

private theorem int_center (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι)
    (d : ι) (θ : ℝ) : Integrable (fun z => 2*cdf μ (base g d z + θ)-1) (sharedLaw μ) := by
  have hm : Measurable (fun z => cdf μ (base g d z + θ)) := (measurable_cdf μ).comp (by unfold base; fun_prop)
  apply (integrable_const (1 : ℝ)).mono' ((measurable_const.mul hm).sub measurable_const).aestronglyMeasurable
  filter_upwards with z
  change |2*cdf μ (base g d z + θ)-1| ≤ 1
  rw [abs_le]
  obtain ⟨h,h'⟩ := cdf_mem_unit μ (base g d z + θ)
  constructor <;> linarith

private theorem bias_conditional (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : LinearCycle ι) (d : ι) (θ : ℝ) :
    bias μ g d θ = ∫ z, 2*cdf μ (base g d z + θ)-1 ∂sharedLaw μ := by
  let π := Measure.pi (fun _ : ι => μ)
  let f (p : Shared ι × (ι → ℝ)) := testSign (base g d p.1 + θ - p.2 d)
  have hm : Measurable f := measurable_testSign.comp (by dsimp [base]; fun_prop)
  have hi : Integrable f ((sharedLaw μ).prod π) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_testSign_le_one _)
  unfold bias
  simp_rw [show ∀ x : CycleNoise ι, base g d x.1 - x.2 d + θ = base g d x.1 + θ - x.2 d by intro; ring]
  change (∫ p, f p ∂(sharedLaw μ).prod π) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with z
  let h := fun q => testSign (base g d z + θ - q)
  have hh : Measurable h := measurable_testSign.comp (measurable_const.sub measurable_id)
  have e := measurePreserving_eval (fun _ : ι => μ) d
  calc
    _ = ∫ q, h q ∂Measure.map (fun v : ι → ℝ => v d) π :=
      (integral_map e.measurable.aemeasurable hh.aestronglyMeasurable).symm
    _ = _ := by rw [e.map_eq]; exact integral_cell_eq_cdf μ _

theorem integral_window_eq_bias (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ) (g : LinearCycle ι) (d : ι) (θ : ℝ) :
    (∫ z, window μ g d θ z ∂sharedLaw μ) = bias μ g d θ := by
  let π := Measure.pi fun _ : ι => μ
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.neg ℝ)
  have hπ : MeasurePreserving e π π :=
    measurePreserving_pi (fun _ : ι => μ) (fun _ : ι => μ) (fun _ => hsym)
  let f := e.prodCongr e
  have hf : MeasurePreserving f (sharedLaw (ι := ι) μ) (sharedLaw μ) := hπ.prod hπ
  let c := fun a (z : Shared ι) => 2*cdf μ (base g d z + a)-1
  have he (z : Shared ι) : c θ (f z) = -(c (-θ) z) := by
    have h : base g d (f z) = -base g d z := by
      change g.a d * (-(z.1 d)) + g.b d * (-(z.1 (g.predecessor d))) + g.c d * (-(z.2 d)) = -base g d z
      unfold base; ring
    simp only [c, h, show -base g d z + θ = -(base g d z + -θ) by ring, Parity.cdf_neg μ hsym]
    ring
  have hinv := hf.integral_comp' (c θ)
  simp_rw [he, integral_neg] at hinv
  have hp (z : Shared ι) : window μ g d θ z = (2:ℝ)⁻¹ * (c θ z - c (-θ) z) := by
    unfold window c
    rw [sub_eq_add_neg (base g d z) θ]
    ring
  rw [bias_conditional, show window μ g d θ = fun z => (2:ℝ)⁻¹ * (c θ z - c (-θ) z) from funext hp,
    integral_const_mul, integral_sub (int_center μ g d θ) (int_center μ g d (-θ))]
  change _ = ∫ z, c θ z ∂sharedLaw μ
  linarith only [hinv]

def withField [DecidableEq ι] (g : LinearCycle ι) (d : ι) (θ : ℝ) : LinearCycle ι :=
  {g with field := fun i => if i = d then θ else 0}

theorem field_reversal [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ) (g : LinearCycle ι)
    (d : ι) (θ : ℝ) (s : ι → Bool) :
    (cycleNoiseLaw μ ι).real ((withField g d θ).positive ⁻¹' {s}) =
      (cycleNoiseLaw μ ι).real ((withField g d (-θ)).positive ⁻¹' {fun i => !(s i)}) := by
  let π := Measure.pi fun _ : ι => μ
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.neg ℝ)
  have hπ : MeasurePreserving e π π := measurePreserving_pi _ _ (fun _ => hsym)
  let f := (e.prodCongr e).prodCongr e
  have hf : MeasurePreserving f (cycleNoiseLaw μ ι) (cycleNoiseLaw μ ι) := (hπ.prod hπ).prod hπ
  let p := withField g d θ
  let n := withField g d (-θ)
  let A := p.positive ⁻¹' {s}
  let B := n.positive ⁻¹' {fun i => !(s i)}
  have hB : MeasurableSet B := (measurable_pi_iff.mpr n.measurable_positive) (MeasurableSet.singleton _)
  have he : A =ᵐ[cycleNoiseLaw μ ι] f ⁻¹' B := by
    filter_upwards [ae_all_iff.mpr (fun i => p.ae_value_ne_zero μ i)] with y hy
    apply propext
    change (p.positive y = s) ↔ n.positive (f y) = (fun i => !(s i))
    have hflip (i : ι) : n.positive (f y) i = !(p.positive y i) := by
      have hv : n.value (f y) i = -p.value y i := by
        change g.a i * (-(y.1.1 i)) + g.b i * (-(y.1.1 (g.predecessor i))) +
          g.c i * (-(y.1.2 i)) - (-(y.2 i)) + (if i = d then -θ else 0) = -p.value y i
        simp only [p, withField, LinearCycle.value]
        split <;> ring
      unfold LinearCycle.positive
      rw [hv]
      rcases lt_or_gt_of_ne (hy i) with h | h <;> simp [h, not_lt.mpr h.le]
    constructor
    · intro h; funext i; rw [hflip, h]
    · intro h; funext i; simpa [hflip] using congrArg Bool.not (congrFun h i)
  calc
    _ = (cycleNoiseLaw μ ι).real (f ⁻¹' B) := measureReal_congr he
    _ = _ := by rw [← map_measureReal_apply hf.measurable hB, hf.map_eq]

theorem bias_eq_signed_strip (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ) (g : LinearCycle ι) (d : ι) (θ : ℝ) :
    bias μ g d θ = testSign θ * (cycleNoiseLaw μ ι).real
      {x | |base g d x.1 - x.2 d| ≤ |θ|} := by
  classical
  let M := cycleNoiseLaw μ ι
  let t (x : CycleNoise ι) := base g d x.1 - x.2 d
  let S := {x : CycleNoise ι | |t x| ≤ |θ|}
  have hme : Measurable t := by unfold t base; fun_prop
  have hs : MeasurableSet S := measurableSet_le (by simpa only [Real.norm_eq_abs] using hme.norm) measurable_const
  have ht (a : ℝ) : Integrable (fun x => testSign (t x + a)) M :=
    (integrable_const (1:ℝ)).mono' (measurable_testSign.comp (hme.add measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_testSign_le_one _)
  have hn (a : ℝ) : ∀ᵐ x ∂M, t x + a ≠ 0 := by
    have h := (withField g d a).ae_value_ne_zero μ d
    simpa [M,t, withField,LinearCycle.value,base] using h
  have he : (fun x => testSign (t x + θ) - testSign (t x + -θ)) =ᵐ[M]
      (fun x => 2 * testSign θ * S.indicator (1 : CycleNoise ι → ℝ) x) := by
    filter_upwards [hn θ, hn (-θ)] with x h1 h2
    by_cases hx : x ∈ S
    · have hh : -|θ| ≤ t x ∧ t x ≤ |θ| := abs_le.mp hx
      simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      rcases lt_trichotomy θ 0 with h | h | h
      · rw [abs_of_neg h] at hh
        have hle : t x + θ < 0 := lt_of_le_of_ne (by linarith [hh.2]) h1
        have hge : 0 < t x + -θ := lt_of_le_of_ne (by linarith [hh.1]) (Ne.symm h2)
        norm_num [testSign, h, not_lt.mpr h.le, hle, not_lt.mpr hle.le, hge]
      · simp [testSign, h]
      · rw [abs_of_pos h] at hh
        have hle : t x + -θ < 0 := lt_of_le_of_ne (by linarith [hh.2]) h2
        have hge : 0 < t x + θ := lt_of_le_of_ne (by linarith [hh.1]) (Ne.symm h1)
        norm_num [testSign, h, not_lt.mpr h.le, hle, not_lt.mpr hle.le, hge]
    · have hh : |θ| < |t x| := lt_of_not_ge hx
      simp only [Set.indicator_of_notMem hx, mul_zero]
      rcases lt_or_gt_of_ne (show t x ≠ 0 by intro h; rw [h, abs_zero] at hh; linarith [abs_nonneg θ]) with h | h
      · rw [abs_of_neg h] at hh
        have h1' : t x + θ < 0 := by linarith [le_abs_self θ]
        have h2' : t x + -θ < 0 := by linarith [neg_le_abs θ]
        simp [testSign,h1',not_lt.mpr h1'.le,h2',not_lt.mpr h2'.le]
      · rw [abs_of_pos h] at hh
        have h1' : 0 < t x + θ := by linarith [neg_le_abs θ]
        have h2' : 0 < t x + -θ := by linarith [le_abs_self θ]
        simp [testSign,h1',h2']
  have ho : bias μ g d (-θ) = -bias μ g d θ := by
    rw [← integral_window_eq_bias μ hsym g d (-θ), ← integral_window_eq_bias μ hsym g d θ, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [window, sub_eq_add_neg])
  have e := integral_congr_ae he
  change (∫ x, testSign (t x + θ) - testSign (t x + -θ) ∂M) = ∫ x, 2*testSign θ * S.indicator (1 : CycleNoise ι → ℝ) x ∂M at e
  rw [integral_sub (ht θ) (ht (-θ)), integral_const_mul, integral_indicator_one hs] at e
  change bias μ g d θ - bias μ g d (-θ) = 2 * testSign θ * M.real S at e
  change bias μ g d θ = testSign θ * M.real S
  linarith only [ho, e]

end MostLikelyDelaunay.FieldResponse
