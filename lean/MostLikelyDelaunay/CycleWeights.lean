-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.CycleCoefficient

open MeasureTheory

namespace MostLikelyDelaunay.CycleWeights

open CycleCoefficient Truncation LocalMeans

theorem below_monotone (μ : Measure ℝ) [IsProbabilityMeasure μ] (a c : ℝ) :
    Monotone (below μ a c) := by
  intro x y hxy
  exact measureReal_mono (fun _ h => lt_of_lt_of_le h hxy)

theorem below_mem_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] (a c y : ℝ) :
    0 ≤ below μ a c y ∧ below μ a c y ≤ 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  unfold below
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem below_center_abs (μ : Measure ℝ) [IsProbabilityMeasure μ] (a c y : ℝ) :
    |below μ a c y - 1/2| ≤ 1/2 := by
  obtain ⟨h,h'⟩ := below_mem_unit μ a c y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem below_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (a c y : ℝ) :
    below μ a c (-y) = 1 - below μ a c y := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  let R := e.prodCongr e
  have hp : MeasurePreserving R (μ.prod μ) (μ.prod μ) := hsym.prod hsym
  let f (r : ℝ × ℝ) := cdf μ (a*r.1 + (-y) + c*r.2)
  let g (r : ℝ × ℝ) := cdf μ (a*r.1 + y + c*r.2)
  have hi : Integrable g (μ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono' ((measurable_cdf μ).comp (by fun_prop)).aestronglyMeasurable
    filter_upwards with r
    change |cdf μ (a*r.1 + y + c*r.2)| ≤ 1
    rw [abs_of_nonneg (cdf_mem_unit μ _).1]
    exact (cdf_mem_unit μ _).2
  have h (r : ℝ × ℝ) : f (R r) = 1 - g r := by
    change cdf μ (a*(-r.1)+(-y)+c*(-r.2)) = 1 - cdf μ _
    rw [show a*(-r.1)+(-y)+c*(-r.2) = -(a*r.1+y+c*r.2) by ring, Parity.cdf_neg μ hsym]
  rw [below_eq_average, below_eq_average]
  calc
    (∫ r, f r ∂μ.prod μ) = ∫ r, f (R r) ∂μ.prod μ := (hp.integral_comp' f).symm
    _ = ∫ r, (1 - g r) ∂μ.prod μ := by simp_rw [h]
    _ = 1 - ∫ r, g r ∂μ.prod μ := by rw [integral_sub (integrable_const _) hi]; simp

theorem below_odd (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (a c y : ℝ) :
    below μ a c (-y) - 1/2 = -(below μ a c y - 1/2) := by
  rw [below_neg μ hsym]; ring

theorem kappa_abs (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (ap a b c : ℝ) :
    kappa μ ap a b c = 4 * ∫ x, (cdf μ (ap*|x|)-1/2)*(below μ a c (b*|x|)-1/2) ∂μ := by
  unfold kappa
  apply congrArg (_ * ·)
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),mul_neg,mul_neg,Parity.cdf_neg μ hsym,below_odd μ hsym]
    ring

theorem comonotone_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x*g x) μ)
    (hmono : ∀ x y, 0 ≤ (f y - f x)*(g y - g x)) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x*g x ∂μ := by
  let A := ∫ x, f x ∂μ
  let B := ∫ x, g x ∂μ
  let W := ∫ x, f x*g x ∂μ
  have integrated (x : Ω) : f x * B + g x * A ≤ f x * g x + W := by
    have step (y : Ω) : f x*g y + g x*f y ≤ f x*g x + f y*g y := by
      nlinarith only [hmono x y]
    have h := integral_mono ((hg.const_mul (f x)).add (hf.const_mul (g x)))
      ((integrable_const (f x*g x)).add hfg) (step)
    simpa only [Pi.add_apply, Pi.mul_apply, integral_add, hg.const_mul (f x), hf.const_mul (g x),
      hfg, integrable_const, integral_const_mul, integral_const, probReal_univ, one_smul, A, B, W] using h
  have h := integral_mono ((hf.mul_const B).add (hg.mul_const A)) (hfg.add (integrable_const W)) integrated
  have hh : A*B + B*A ≤ W+W := by
    simpa only [Pi.add_apply, Pi.mul_apply, integral_add, hf.mul_const B, hg.mul_const A,
      hfg, integrable_const, integral_mul_const, integral_const, probReal_univ, one_smul, A, B, W] using h
  change A*B ≤ W
  linarith [mul_comm A B]

theorem kappa_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (ap a b c t lo hi : ℝ)
    (hap : 0 ≤ ap) (hmean : 1/8 ≤ ∫ x, (cdf μ (ap*|x|)-1/2) ∂μ)
    (ht : 0 ≤ t) (hlo : 0 ≤ lo)
    (hresp : ∀ y, 0 ≤ y → lo*clip t y ≤ below μ a c (b*y)-1/2 ∧
      below μ a c (b*y)-1/2 ≤ hi*clip t y) :
    lo/2 * mean μ t ≤ kappa μ ap a b c ∧ kappa μ ap a b c ≤ 2*hi*mean μ t := by
  let f (x : ℝ) := cdf μ (ap*|x|)-1/2
  let g (x : ℝ) := below μ a c (b*|x|)-1/2
  let v := clip t
  have Fmono : Monotone (cdf μ) := fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  have Fzero := Parity.cdf_neg μ hsym 0
  rw [neg_zero] at Fzero
  have mf : Measurable f := ((measurable_cdf μ).comp (by fun_prop)).sub measurable_const
  have mg : Measurable g := ((below_monotone μ a c).measurable.comp (by fun_prop)).sub measurable_const
  have hf0 (x : ℝ) : 0 ≤ f x := by
    have := Fmono (mul_nonneg hap (abs_nonneg x))
    dsimp [f]; linarith
  have hf1 (x : ℝ) : f x ≤ 1/2 := by dsimp [f]; linarith [(cdf_mem_unit μ (ap*|x|)).2]
  have hfl (x : ℝ) : lo*v x ≤ g x ∧ g x ≤ hi*v x := by simpa only [g,v,clip,abs_abs] using hresp |x| (abs_nonneg x)
  have hg0 (x : ℝ) : 0 ≤ g x := (mul_nonneg hlo (clip_nonneg ht x)).trans (hfl x).1
  have hg1 (x : ℝ) : g x ≤ 1/2 := (le_abs_self _).trans (below_center_abs μ a c (b*|x|))
  have hf : Integrable f μ := by
    apply (integrable_const (1/2 : ℝ)).mono' mf.aestronglyMeasurable
    filter_upwards with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 x)] using hf1 x
  have hv : Integrable v μ := integrable_clip μ ht
  have hfg : Integrable (fun x => f x * g x) μ := hf.mul_bdd (c := 1/2) mg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hg0 x)] using hg1 x)
  have hfv : Integrable (fun x => f x * v x) μ := hf.mul_bdd (c := 1) (measurable_clip t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by change |clip t x| ≤ 1; rw [abs_of_nonneg (clip_nonneg ht x)]; exact clip_le_one t x)
  have inc {x y : ℝ} (hxy : |x| ≤ |y|) : f x ≤ f y ∧ v x ≤ v y :=
    ⟨sub_le_sub_right (Fmono (mul_le_mul_of_nonneg_left hxy hap)) _, min_le_min_right _ (mul_le_mul_of_nonneg_left hxy ht)⟩
  have corr := comonotone_mean μ f v hf hv hfv (fun x y => by
    rcases le_total |x| |y| with h|h
    · exact mul_nonneg (sub_nonneg.mpr (inc h).1) (sub_nonneg.mpr (inc h).2)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (inc h).1) (sub_nonpos.mpr (inc h).2))
  have low := integral_mono (hfv.const_mul lo) hfg (fun x => show lo*(f x*v x) ≤ f x*g x by
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hfl x).1 (hf0 x))
  rw [integral_const_mul] at low
  have up := integral_mono hfg (hv.const_mul ((1/2)*hi)) (fun x => show f x*g x ≤ (1/2)*hi*v x by
    calc _ ≤ (1/2)*g x := mul_le_mul_of_nonneg_right (hf1 x) (hg0 x)
         _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hfl x).2 (by norm_num : 0 ≤ (1/2:ℝ)))
  rw [integral_const_mul] at up
  rw [kappa_abs μ hsym]
  change lo/2*mean μ t ≤ 4*(∫ x, f x*g x ∂μ) ∧ 4*(∫ x, f x*g x ∂μ) ≤ 2*hi*mean μ t
  have cmean : (1/8)*mean μ t ≤ ∫ x, f x*v x ∂μ :=
    (mul_le_mul_of_nonneg_right hmean (mean_nonneg μ ht)).trans corr
  have belowMean := (mul_le_mul_of_nonneg_left cmean hlo).trans low
  change (∫ x, f x*g x ∂μ) ≤ (1/2)*hi*mean μ t at up
  constructor <;> linarith only [belowMean,up]

end MostLikelyDelaunay.CycleWeights
