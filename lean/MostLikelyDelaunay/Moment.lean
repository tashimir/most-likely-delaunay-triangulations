-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.CandidateScales

namespace MostLikelyDelaunay.Moment
open MeasureTheory Filter Truncation DyadicScales
open scoped Topology

theorem first_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Integrable (fun x : ℝ => x^2) μ) : Integrable (fun x : ℝ => |x|) μ := by
  apply ((integrable_const (1:ℝ)).add h).mono' (by fun_prop)
  filter_upwards with x
  change ‖|x|‖ ≤ 1+x^2
  rw [Real.norm_eq_abs,abs_abs]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : Integrable (fun x : ℝ => x^2) μ)
    {t : ℝ} (ht : 0≤t) :
    mean μ t ≤ t*(∫ x : ℝ, |x| ∂μ) ∧ joint μ t t ≤ t^2*(∫ x : ℝ, x^2 ∂μ) := by
  constructor
  · rw [←integral_const_mul]
    exact integral_mono (integrable_clip μ ht) ((first_moment μ h).const_mul t)
      (fun x => min_le_left (t*|x|) 1)
  · rw [←integral_const_mul]
    apply integral_mono (integrable_clip_mul μ ht ht) (h.const_mul _)
    intro x
    change clip t x * clip t x ≤ t^2*x^2
    have b := mul_self_le_mul_self (clip_nonneg ht x) (min_le_left (t*|x|) 1)
    simpa only [←sq,mul_pow,sq_abs] using b

theorem one_scale (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : Integrable (fun x : ℝ => x^2) μ) {c budget maxScale : ℝ}
    (hc : 0<c) (hb : 0<budget) (hmax : 0<maxScale) :
    ∃ K : ℕ, 3≤K ∧ ∀ ℓ : ℕ, 1≤ℓ → ∀ m : ℕ, (m:ℝ)≤2^ℓ →
      let t := scale (K*ℓ)
      t<maxScale ∧ joint μ t t < c * mean μ t ∧ (m:ℝ)^2 * mean μ t < budget := by
  let A := ∫ x : ℝ, |x| ∂μ
  let V := ∫ x : ℝ, x^2 ∂μ
  have a : 0≤A := integral_nonneg (fun _ => abs_nonneg _)
  have v : 0≤V := integral_nonneg (fun _ => sq_nonneg _)
  have unit := mean_one_pos μ
  obtain ⟨K,hK,small⟩ := CandidateScales.uniform_exponent
    (lt_min hmax (div_pos (mul_pos hc unit) (by positivity : 0<V+1)))
    (div_pos hb (by positivity : 0<A+1))
  refine ⟨K,hK,?_⟩
  intro ℓ hℓ m hm
  let t := scale (K*ℓ)
  have ht : 0<t := scale_pos _
  obtain ⟨cut,acc⟩ := small ℓ hℓ
  have localBound := (lt_div_iff₀ (by positivity : 0<V+1)).1 (cut.trans_le (min_le_right ..))
  have totalBound := (lt_div_iff₀ (by positivity : 0<A+1)).1 (acc m hm)
  change t*(V+1)<c*mean μ 1 at localBound
  change (m:ℝ)^2*t*(A+1)<budget at totalBound
  obtain ⟨first,second⟩ := bounds μ h ht.le
  change mean μ t≤t*A at first
  change joint μ t t≤t^2*V at second
  refine ⟨cut.trans_le (min_le_left ..),?_,?_⟩
  · calc
      joint μ t t ≤ t^2*V := second
      _ < c*(mean μ 1*t) := by nlinarith only [mul_lt_mul_of_pos_right localBound ht,sq_pos_of_pos ht]
      _ ≤ c*mean μ t := mul_le_mul_of_nonneg_left (mean_lower μ ht.le (scale_le_one _)) hc.le
  · have b := mul_le_mul_of_nonneg_left first (sq_nonneg (m:ℝ))
    nlinarith only [b,totalBound,mul_nonneg (sq_nonneg (m:ℝ)) ht.le]

end MostLikelyDelaunay.Moment
