-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.FieldCenter
import MostLikelyDelaunay.FieldWeighted
import MostLikelyDelaunay.FieldComparison

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FieldGap

open CellTests BlockLaw FieldLaw FieldResponse Truncation LocalMeans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phase_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ)
    (g : LinearCycle ι) (d : ι) (θ : ℝ) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t) :
    |normalized μ (withField g d θ) (fun _ => true) - normalized μ (withField g d θ) (fun _ => false) -
      2*bias μ g d θ| ≤ 4*G*|θ| * (Real.exp (12*C*Fintype.card ι*mean μ t) - 1) := by
  classical
  let S := (Finset.univ : Finset ι).erase d
  let g₀ := withField g d 0
  let η := window μ g d θ
  have hA := mean_nonneg μ ht
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hB : 0 ≤ 2*G*|θ| := by positivity
  have hc₀ (i : ι) (_hi : i ∈ S) : |g₀.b i| ≤ C₀*t ∧ |g₀.c i| ≤ C₀*t := hbc i
  have ht₀ (i : ι) (_hi : i ∈ S) : |g₀.field i| ≤ mean μ t := by simpa [g₀,withField] using hA
  have center := FieldCenter.weighted_main μ hsym g₀ d S (fun _ => 1) η
    (Finset.notMem_erase _ _) (by norm_num) (measurable_window μ g d θ) (window_bound μ g d θ hLip)
    (window_local μ g d θ) (window_even μ hsym g d θ)
  have baseEstimate := FieldWeighted.product_difference μ hsym g₀ hp hLip hG ht hC hCG hGC S
    hc₀ ht₀ (fun _ => 1) (by norm_num) η (2*G*|θ|) hB (measurable_window μ g d θ)
    (window_bound μ g d θ hLip)
  rw [center, integral_window_eq_bias μ hsym g d θ] at baseEstimate
  change |(∫ z, η z * ∏ i ∈ S, factor μ g₀ (fun _ => true) i z ∂sharedLaw μ) -
      bias μ g d θ| ≤ _ at baseEstimate
  have hn : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ S
  have harg : 12*C*S.card*mean μ t ≤ 12*C*Fintype.card ι*mean μ t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) hA
  rw [FieldComparison.phase_integral μ hsym g d θ, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2*((2*G*|θ|)*(Real.exp (12*C*S.card*mean μ t)-1)) := mul_le_mul_of_nonneg_left baseEstimate (by norm_num)
    _ ≤ 2*((2*G*|θ|)*(Real.exp (12*C*Fintype.card ι*mean μ t)-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr harg) 1) hB) (by norm_num)
    _ = _ := by ring

theorem phase_gap_linear (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ)
    (g : LinearCycle ι) (d : ι) (θ : ℝ) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hsmall : Real.exp (12*C*Fintype.card ι*mean μ t) ≤ 3/2) :
    |normalized μ (withField g d θ) (fun _ => true) - normalized μ (withField g d θ) (fun _ => false) -
      2*bias μ g d θ| ≤ 72*C*G*Fintype.card ι*mean μ t*|θ| := by
  let x : ℝ := 12*C*Fintype.card ι*mean μ t
  have ha := mean_nonneg μ ht
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have htaylor : Real.exp x - 1 ≤ x*Real.exp x := by linarith only [h]
  have hb := htaylor.trans (mul_le_mul_of_nonneg_left hsmall hx)
  calc
    _ ≤ 4*G*|θ| * (Real.exp x-1) := phase_gap μ hsym g d θ hp hLip hG ht hC hCG hGC hbc
    _ ≤ 4*G*|θ| * (x*(3/2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by dsimp [x]; ring

end MostLikelyDelaunay.FieldGap
