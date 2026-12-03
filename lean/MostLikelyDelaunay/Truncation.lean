-- Supports "Uniform convergence of test densities" in the paper.
import MostLikelyDelaunay.LocalMeans
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory

namespace MostLikelyDelaunay.Truncation

noncomputable def clip (t x : ℝ) : ℝ := min (t * |x|) 1

noncomputable def mean (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, clip t x ∂μ

noncomputable def joint (μ : Measure ℝ) (t s : ℝ) : ℝ :=
  ∫ x, clip t x * clip s x ∂μ

theorem clip_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 ≤ clip t x :=
  le_min (mul_nonneg ht (abs_nonneg _)) zero_le_one

theorem clip_le_one (t x : ℝ) : clip t x ≤ 1 := min_le_right _ _

theorem measurable_clip (t : ℝ) : Measurable (clip t) := by
  unfold clip
  fun_prop

theorem integrable_clip (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (clip t) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_clip t).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg ht x)] using clip_le_one t x

theorem integrable_clip_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) : Integrable (fun x => clip t x * clip s x) μ := by
  apply (integrable_const (1 : ℝ)).mono' ((measurable_clip t).mul (measurable_clip s)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖clip t x * clip s x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (clip_nonneg ht x) (clip_nonneg hs x))]
    exact (mul_le_of_le_one_left (clip_nonneg hs x) (clip_le_one t x)).trans (clip_le_one s x)

theorem mean_nonneg (μ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mean μ t :=
  integral_nonneg (clip_nonneg ht)

theorem mean_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    mean μ t ≤ 1 := by
  simpa [mean] using integral_mono (integrable_clip μ ht) (integrable_const (1 : ℝ)) (clip_le_one t)

theorem joint_nonneg (μ : Measure ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ joint μ t s := integral_nonneg fun x => mul_nonneg (clip_nonneg ht x) (clip_nonneg hs x)

theorem joint_le_mean_right (μ : Measure ℝ) [IsProbabilityMeasure μ] {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) : joint μ t s ≤ mean μ s :=
  integral_mono (integrable_clip_mul μ ht hs) (integrable_clip μ hs)
    (fun x => mul_le_of_le_one_left (clip_nonneg hs x) (clip_le_one t x))

theorem mean_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hle : s ≤ t) : mean μ s ≤ mean μ t :=
  integral_mono (integrable_clip μ hs) (integrable_clip μ ht)
    (fun x => min_le_min_right _ (mul_le_mul_of_nonneg_right hle (abs_nonneg x)))

theorem means_le_joint (μ : Measure ℝ) [IsProbabilityMeasure μ] {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) : mean μ t * mean μ s ≤ joint μ t s := by
  let f := clip t
  let g := clip s
  have hf : Integrable f μ := integrable_clip μ ht
  have hg : Integrable g μ := integrable_clip μ hs
  have hfg : Integrable (fun x => f x * g x) μ := integrable_clip_mul μ ht hs
  have step (x y : ℝ) :
      f x * g y + g x * f y ≤ f x * g x + f y * g y := by
    have inc {v x y : ℝ} (hv : 0 ≤ v) (hxy : |x| ≤ |y|) : clip v x ≤ clip v y :=
      min_le_min_right _ (mul_le_mul_of_nonneg_left hxy hv)
    rcases le_total |x| |y| with h | h
    · have hfxy : f x ≤ f y := inc ht h
      have hgxy : g x ≤ g y := inc hs h
      nlinarith only [mul_nonneg (sub_nonneg.mpr hfxy) (sub_nonneg.mpr hgxy)]
    · have hfxy : f y ≤ f x := inc ht h
      have hgxy : g y ≤ g x := inc hs h
      nlinarith only [mul_nonneg (sub_nonneg.mpr hfxy) (sub_nonneg.mpr hgxy)]
  let A := ∫ x, f x ∂μ
  let B := ∫ x, g x ∂μ
  let W := ∫ x, f x * g x ∂μ
  have integrated (x : ℝ) : f x * B + g x * A ≤ f x * g x + W := by
    have h := integral_mono ((hg.const_mul (f x)).add (hf.const_mul (g x)))
      ((integrable_const (f x * g x)).add hfg) (step x)
    simpa only [Pi.add_apply, Pi.mul_apply, integral_add,
      hg.const_mul (f x), hf.const_mul (g x), hfg, integrable_const, integral_const_mul,
      integral_const, probReal_univ, one_smul, A, B, W] using h
  have h := integral_mono ((hf.mul_const B).add (hg.mul_const A))
    (hfg.add (integrable_const W)) integrated
  have hh : A * B + B * A ≤ W + W := by
    simpa only [Pi.add_apply, Pi.mul_apply, integral_add,
      hf.mul_const B, hg.mul_const A, hfg, integrable_const, integral_mul_const,
      integral_const, probReal_univ, one_smul, A, B, W] using h
  change A * B ≤ W
  linarith [mul_comm A B]

theorem cdf_lipschitz_of_domination (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G : ℝ} (hG : 0 ≤ G) (hdom : μ ≤ ENNReal.ofReal G • volume) (x y : ℝ) :
    |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G * |x-y| := by
  have inc {u v : ℝ} (huv : u ≤ v) : LocalMeans.cdf μ v - LocalMeans.cdf μ u ≤ G * (v-u) := by
    have hd : Set.Iic v \ Set.Iic u = Set.Ioc u v := by
      ext r
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le, and_comm]
    have he := measureReal_sdiff (μ := μ) (Set.Iic_subset_Iic.mpr huv) measurableSet_Iic
    rw [hd] at he
    unfold LocalMeans.cdf
    rw [← he]
    have hb := hdom (Set.Ioc u v)
    rw [Measure.smul_apply, smul_eq_mul, Real.volume_Ioc] at hb
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hb
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hG,
      ENNReal.toReal_ofReal (sub_nonneg.mpr huv)] using hr
  have mono : Monotone (LocalMeans.cdf μ) := fun _ _ h =>
    measureReal_mono (Set.Iic_subset_Iic.mpr h)
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (mono h)), abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact inc h
  · rw [abs_of_nonneg (sub_nonneg.mpr (mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact inc h

theorem cdf_lipschitz_of_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G : ℝ} (hG : 0 ≤ G) (g : ℝ → ENNReal) (hlaw : μ = volume.withDensity g)
    (hg : ∀ᵐ r ∂(volume : Measure ℝ), g r ≤ ENNReal.ofReal G) (x y : ℝ) :
    |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G * |x-y| := by
  apply cdf_lipschitz_of_domination μ hG
  rw [hlaw, ← withDensity_const]
  exact withDensity_mono hg

end MostLikelyDelaunay.Truncation
