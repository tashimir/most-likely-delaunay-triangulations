-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.LocalMeans

open MeasureTheory

namespace MostLikelyDelaunay.PointwiseMajorants

private theorem single_increment {F : ℝ → ℝ} {G C₀ C t : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hLip : ∀ x y, |F x - F y| ≤ G * |x - y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G * C₀ ≤ C)
    {k : ℝ} (hk : |k| ≤ C₀ * t) (x v : ℝ) :
    |F (x + k * v) - F x| ≤ C * min (t * |v|) 1 := by
  by_cases hv : t * |v| ≤ 1
  · rw [min_eq_left hv]
    calc
      _ ≤ G * |(x + k * v) - x| := hLip _ _
      _ = G * |k| * |v| := by rw [add_sub_cancel_left, abs_mul, mul_assoc]
      _ ≤ G * (C₀ * t) * |v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hG) (abs_nonneg _)
      _ = G * C₀ * (t * |v|) := by ring
      _ ≤ C * (t * |v|) := mul_le_mul_of_nonneg_right hCG (mul_nonneg ht (abs_nonneg _))
  · rw [min_eq_right (le_of_not_ge hv), mul_one]
    apply le_trans _ hC
    rw [abs_le]
    exact ⟨by linarith [(hF x).2, (hF (x + k*v)).1],
      by linarith [(hF x).1, (hF (x + k*v)).2]⟩

private theorem two_increments {F : ℝ → ℝ} {G C₀ C t : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hLip : ∀ x y, |F x - F y| ≤ G * |x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G * C₀ ≤ C)
    {k l : ℝ} (hk : |k| ≤ C₀*t) (hl : |l| ≤ C₀*t) (x v w : ℝ) :
    |F (x+k*v+l*w)-F x| ≤ C*(min (t*|v|) 1 + min (t*|w|) 1) := by
  calc
    _ ≤ |F (x+k*v+l*w)-F (x+k*v)| + |F (x+k*v)-F x| := abs_sub_le _ _ _
    _ ≤ C * min (t*|w|) 1 + C * min (t*|v|) 1 :=
      add_le_add (single_increment hF hLip hG ht hC hCG hl _ _)
        (single_increment hF hLip hG ht hC hCG hk _ _)
    _ = _ := by ring

theorem correction_bound {ι : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G C₀ C t : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G * |x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C)
    (pred : ι → ι) (a b c θ : ι → ℝ) (i : ι) (u : ι → ℝ) (v : ℝ)
    (hb : |b i| ≤ C₀*t) (hc : |c i| ≤ C₀*t) :
    |BridgeTerms.correction (LocalMeans.cdf μ) pred a b c θ i u v| ≤
      2*C*(min (t*|u (pred i)|) 1 + min (t*|v|) 1) + 2*G*|θ i| := by
  let x := a i*u i
  let s := x + b i*u (pred i) + c i*v
  have h1 := two_increments (LocalMeans.cdf_mem_unit μ) hLip hG ht hC hCG hb hc x (u (pred i)) v
  have h2 : |LocalMeans.cdf μ (s+θ i) - LocalMeans.cdf μ s| ≤ G * |θ i| := by
    simpa only [add_sub_cancel_left] using hLip (s+θ i) s
  have h3 := abs_sub_le (LocalMeans.cdf μ (s+θ i)) (LocalMeans.cdf μ s) (LocalMeans.cdf μ x)
  change |(2 * LocalMeans.cdf μ (s+θ i) - 1) - (2*LocalMeans.cdf μ x - 1)| ≤ _
  rw [show (2 * LocalMeans.cdf μ (s+θ i) - 1) - (2*LocalMeans.cdf μ x - 1) =
      2*(LocalMeans.cdf μ (s+θ i) - LocalMeans.cdf μ x) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |LocalMeans.cdf μ s - LocalMeans.cdf μ x| ≤ _ at h1
  linarith only [h1,h2,h3]

theorem response_eq_integral_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a b c v w : ℝ) :
    Bridge.response μ a b c (v,w) = ∫ u, (2 * LocalMeans.cdf μ (a*u + b*v - c*w) - 1) ∂μ := by
  let f := fun r : ℝ × ℝ => Bridge.testSign (a*r.1 + b*v - c*w - r.2)
  have hf : Integrable f (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall (fun _ => LocalMeans.norm_testSign_le_one _))
    exact (LocalMeans.measurable_testSign.comp (by fun_prop)).aestronglyMeasurable
  change ∫ r, f r ∂μ.prod μ = _
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards with u
  exact LocalMeans.integral_cell_eq_cdf μ (a*u + b*v - c*w)

private theorem integrable_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (a e : ℝ) :
    Integrable (fun u => 2 * LocalMeans.cdf μ (a*u+e)-1) μ := by
  have hm : Measurable (fun u => 2 * LocalMeans.cdf μ (a*u+e)-1) := by
    apply Measurable.sub _ measurable_const
    exact measurable_const.mul ((LocalMeans.measurable_cdf μ).comp (by fun_prop))
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro u
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨h0,h1⟩ := LocalMeans.cdf_mem_unit μ (a*u+e)
  constructor <;> linarith

theorem bridge_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G * |x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C)
    (a b c v w : ℝ) (hb : |b| ≤ C₀*t) (hc : |c| ≤ C₀*t) :
    |Bridge.response μ a b c (v,w)| ≤ 2*C*(min (t*|v|) 1 + min (t*|w|) 1) := by
  let F := LocalMeans.cdf μ
  let s := fun u : ℝ => 2 * F (a*u + b*v - c*w) - 1
  let z := fun u : ℝ => 2 * F (a*u) - 1
  have hi : Integrable s μ := by
    simpa only [s, F, ← add_sub_assoc] using integrable_shift μ a (b*v-c*w)
  have hj : Integrable z μ := by simpa [z, F] using integrable_shift μ a 0
  have hbase := Bridge.response_odd hsym a b c 0 0
  simp only [neg_zero] at hbase
  have hj0 : (∫ u, z u ∂μ) = 0 := by
    rw [response_eq_integral_cdf] at hbase
    simp only [mul_zero, add_zero, sub_zero] at hbase
    change (∫ u, 2 * F (a*u)-1 ∂μ) = 0
    linarith
  have heq : Bridge.response μ a b c (v,w) = ∫ u, s u - z u ∂μ := by
    rw [integral_sub hi hj, hj0, sub_zero]
    exact response_eq_integral_cdf μ a b c v w
  rw [heq, ← Real.norm_eq_abs]
  suffices h : ∀ u, ‖s u - z u‖ ≤ 2*C*(min (t*|v|) 1 + min (t*|w|) 1) by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)
  intro u
  have hh := two_increments (LocalMeans.cdf_mem_unit μ) hLip hG ht hC hCG hb
    (k := b) (l := -c) (by simpa using hc) (a*u) v w
  change ‖(2 * F (a*u + b*v - c*w) - 1) - (2 * F (a*u) - 1)‖ ≤ _
  rw [Real.norm_eq_abs, show (2 * F (a*u + b*v - c*w) - 1) - (2 * F (a*u) - 1) =
          2*(F (a*u + b*v - c*w)-F (a*u)) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [neg_mul, ← sub_eq_add_neg] at hh
  linarith only [hh]

theorem effective_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (a t : ℝ) :
    LocalMeans.cdf ((μ.prod μ).map (fun z : ℝ × ℝ => z.2 - a*z.1)) t =
      ∫ u, LocalMeans.cdf μ (a*u+t) ∂μ := by
  let f := fun z : ℝ × ℝ => z.2 - a*z.1
  let S := f ⁻¹' Set.Iic t
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hS : MeasurableSet S := hm measurableSet_Iic
  have hi : Integrable (S.indicator (1 : (ℝ × ℝ) → ℝ)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS
  calc
    _ = (μ.prod μ).real S := map_measureReal_apply hm measurableSet_Iic
    _ = ∫ z, S.indicator (1 : (ℝ × ℝ) → ℝ) z ∂μ.prod μ := (integral_indicator_one hS).symm
    _ = _ := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards with u
      calc
        _ = ∫ q, (Set.Iic (a*u+t)).indicator (1 : ℝ → ℝ) q ∂μ := by
          apply integral_congr_ae
          filter_upwards with q
          have h : (u,q) ∈ S ↔ q ∈ Set.Iic (a*u+t) := by
            change q - a*u ≤ t ↔ q ≤ a*u+t
            constructor <;> intro h <;> linarith
          by_cases eq : q ∈ Set.Iic (a*u+t)
          · simp [Set.indicator_of_mem, eq, h.mpr eq]
          · simp [Set.indicator_of_notMem, eq, mt h.mp eq]
        _ = _ := integral_indicator_one measurableSet_Iic

theorem effective_cdf_lipschitz (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) {G : ℝ}
    (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|) (x y : ℝ) :
    let F := LocalMeans.cdf ((μ.prod μ).map (fun z : ℝ × ℝ => z.2 - a*z.1))
    |F x - F y| ≤ G*|x-y| := by
  dsimp only
  rw [effective_cdf, effective_cdf]
  have hi (v : ℝ) : Integrable (fun u => LocalMeans.cdf μ (a*u+v)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ((LocalMeans.measurable_cdf μ).comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with u
    obtain ⟨h0,h1⟩ := LocalMeans.cdf_mem_unit μ (a*u+v)
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  rw [← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  suffices h : ∀ u : ℝ, ‖LocalMeans.cdf μ (a*u+x) - LocalMeans.cdf μ (a*u+y)‖ ≤ G*|x-y| by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)
  intro u
  simpa only [Real.norm_eq_abs, add_sub_add_left_eq_sub] using hLip (a*u+x) (a*u+y)

end MostLikelyDelaunay.PointwiseMajorants
