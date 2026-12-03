-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullRoundShift
import MostLikelyDelaunay.HullBridge

namespace MostLikelyDelaunay.HullRoundCap
open MeasureTheory ProbabilityTheory Set IncirclePolynomial
open HullAntiConcentration HullGaussianRegion HullScoreTransfer
open HullRoundShift HullGeometry HullSupport HullBridge

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

noncomputable def profile (a b c o : Point) (s : ℝ) : Point → ℝ :=
  (crosses a b c s).indicator fun z => standardPair.real (Prod.mk z ⁻¹' randomCap a b c o s)

private theorem crosses_meas (a b c : Point) (s : ℝ) : MeasurableSet (crosses a b c s) := by
  apply measurableSet_lt _ measurable_const
  unfold orient; fun_prop

private theorem cap_meas (a b c o : Point) (s : ℝ) : MeasurableSet (randomCap a b c o s) := by
  have f : Continuous (fun z : Point×Point => (c+s • z.1,o+z.2)) := by fun_prop
  have e : randomCap a b c o s = (fun z : Point×Point => (c+s • z.1,o+z.2)) ⁻¹'
      {z : Point × Point | z.2 ∈ convexHull ℝ ({a,b,z.1}:Set Point)} := by
    ext z
    simp only [randomCap, mem_preimage, mem_ofPred_eq]
  rw [e]
  exact (HullEvents.cap_event a b).preimage f.measurable

private theorem profile_meas (a b c o : Point) (s : ℝ) : Measurable (profile a b c o s) := by
  unfold profile
  refine Measurable.indicator ?_ (crosses_meas a b c s)
  simp only [measureReal_def]
  exact (measurable_measure_prodMk_left (cap_meas a b c o s)).ennreal_toReal

private theorem profile_range (a b c o : Point) (s : ℝ) (z : Point) :
    0 ≤ profile a b c o s z ∧ profile a b c o s z ≤ 1 := by
  unfold profile
  by_cases h : z ∈ crosses a b c s
  · rw [indicator_of_mem h]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · simp [h]

private theorem profile_le (a b c o : Point) (s : ℝ) (z : Point) :
    profile a b c o s z ≤ (crosses a b c s).indicator 1 z := by
  unfold profile
  by_cases h : z ∈ crosses a b c s
  · rw [indicator_of_mem h, indicator_of_mem h]; exact measureReal_le_one
  · simp [h]

private theorem profile_int (a b c o : Point) (s : ℝ) : Integrable (profile a b c o s) standardPair :=
  (integrable_const (1:ℝ)).mono' (profile_meas a b c o s).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (profile_range a b c o s z).1]
      exact (profile_range a b c o s z).2)

private theorem moved (c v z : Point) (s : ℝ) : c + s • v + s • z = c + s • (z + v) := by
  rw [smul_add]; abel

theorem crosses_shift (a b c : Point) (s : ℝ) (v : Point) :
    crosses a b (c + s • v) s = (fun z => z + v) ⁻¹' crosses a b c s := by
  ext z
  simp only [crosses, mem_ofPred_eq, mem_preimage, moved]

theorem profile_shift (a b c o : Point) (s : ℝ) (v z : Point) :
    profile a b (c + s • v) o s z = profile a b c o s (z + v) := by
  have hf : (fun z => standardPair.real (Prod.mk z ⁻¹' randomCap a b (c + s • v) o s)) =
      (fun z => standardPair.real (Prod.mk z ⁻¹' randomCap a b c o s)) ∘ (fun z => z + v) := by
    funext w
    simp only [Function.comp_apply]
    congr 1
    ext y
    simp only [randomCap, mem_preimage, mem_ofPred_eq, moved]
  unfold profile
  rw [crosses_shift, hf, indicator_comp_right]

theorem numerator_eq (a b c o : Point) (s : ℝ) :
    (∫ z in crosses a b c s, standardPair.real (Prod.mk z ⁻¹' randomCap a b c o s) ∂standardPair) =
      ∫ z, profile a b c o s z ∂standardPair :=
  (integral_indicator (crosses_meas a b c s)).symm

theorem numerator_move (a b c o : Point) (s : ℝ) (v : Point) :
    |∫ z, profile a b (c + s • v) o s z ∂standardPair - ∫ z, profile a b c o s z ∂standardPair| ≤
      cost v := by
  simp only [profile_shift]
  exact plane_function_shift v (profile_meas a b c o s) (fun z => (profile_range a b c o s z).1)
    (fun z => (profile_range a b c o s z).2)

theorem crossing_move (a b c : Point) (s : ℝ) (v : Point) :
    |standardPair.real (crosses a b (c + s • v) s) - standardPair.real (crosses a b c s)| ≤ cost v := by
  rw [crosses_shift]
  exact plane_event_shift v (crosses_meas a b c s)

private theorem ratio_move {n p n' p' ε : ℝ} (hn' : 0 ≤ n') (hnp' : n' ≤ p') (hp : 0 < p)
    (h1 : |n' - n| ≤ ε) (h2 : |p' - p| ≤ ε) : |n'/p' - n/p| ≤ 2*ε/p := by
  have r0 : 0 ≤ n'/p' := div_nonneg hn' (hn'.trans hnp')
  have r1 : n'/p' ≤ 1 := div_le_one_of_le₀ hnp' (hn'.trans hnp')
  have nr : n' = n'/p' * p' := by
    rcases eq_or_lt_of_le (hn'.trans hnp') with h | h
    · have z : n' = 0 := le_antisymm (by rw [← h] at hnp'; exact hnp') hn'
      rw [z, zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ h.ne']
  have eq : n'/p' - n/p = (n'/p'*(p - p') + (n' - n))/p := by
    rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ n hp.ne']
    linear_combination -nr
  rw [eq, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
  have h3 : |n'/p'*(p - p')| ≤ ε := by
    rw [abs_mul, abs_of_nonneg r0, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans h2
  calc |n'/p'*(p - p') + (n' - n)| ≤ |n'/p'*(p - p')| + |n' - n| := abs_add_le _ _
    _ ≤ 2*ε := by linarith

theorem cap_ratio_move (a b c o : Point) (s : ℝ) (v : Point)
    (hp : 0 < standardPair.real (crosses a b c s)) :
    |(∫ z in crosses a b (c + s • v) s,
        standardPair.real (Prod.mk z ⁻¹' randomCap a b (c + s • v) o s) ∂standardPair) /
        standardPair.real (crosses a b (c + s • v) s) -
      (∫ z in crosses a b c s, standardPair.real (Prod.mk z ⁻¹' randomCap a b c o s) ∂standardPair) /
        standardPair.real (crosses a b c s)| ≤
      2 * cost v / standardPair.real (crosses a b c s) := by
  rw [numerator_eq, numerator_eq]
  refine ratio_move (integral_nonneg fun z => (profile_range _ _ _ _ _ z).1) ?_ hp
    (numerator_move a b c o s v) (crossing_move a b c s v)
  rw [← integral_indicator_one (crosses_meas _ _ _ _)]
  exact integral_mono (profile_int _ _ _ _ _) ((integrable_const 1).indicator (crosses_meas _ _ _ _))
    (profile_le _ _ _ _ _)

theorem capMean_move {m : ℕ} (cen cen' : Fin m → Point) (s : Fin m → ℝ) (o : Point) (i : Fin m)
    (hs : s i ≠ 0) (hp : 0 < crossingProb cen s i) :
    |capMean cen' s o i - capMean cen s o i| ≤
      2 * cost ((s i)⁻¹ • (cen' i - cen i)) / crossingProb cen s i := by
  have hc : cen' i = cen i + s i • ((s i)⁻¹ • (cen' i - cen i)) := by
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]; abel
  set v := (s i)⁻¹ • (cen' i - cen i)
  unfold capMean crossingProb crossing at *
  rw [hc]
  exact cap_ratio_move _ _ _ _ _ _ hp

theorem crossingProb_move {m : ℕ} (cen cen' : Fin m → Point) (s : Fin m → ℝ) (i : Fin m)
    (hs : s i ≠ 0) :
    |crossingProb cen' s i - crossingProb cen s i| ≤ cost ((s i)⁻¹ • (cen' i - cen i)) := by
  have hc : cen' i = cen i + s i • ((s i)⁻¹ • (cen' i - cen i)) := by
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]; abel
  set v := (s i)⁻¹ • (cen' i - cen i)
  unfold crossingProb crossing
  rw [hc]
  exact crossing_move _ _ _ _ _

theorem cost_move {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (small : δ ≤ s) {c c' : Point}
    (close : (c'.1 - c.1)^2 + (c'.2 - c.2)^2 ≤ δ^2) : cost (s⁻¹ • (c' - c)) ≤ δ / s := by
  apply cost_le (div_nonneg hδ hs.le) ((div_le_one hs).2 small)
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  have e : (s⁻¹ * (c'.1 - c.1))^2 + (s⁻¹ * (c'.2 - c.2))^2 =
      ((c'.1 - c.1)^2 + (c'.2 - c.2)^2)/s^2 := by
    field_simp
  rw [e, div_pow]
  exact div_le_div_of_nonneg_right close (sq_nonneg s)

theorem centre_move {m : ℕ} (cen cen' : Fin m → Point) (s : Fin m → ℝ) (o : Point) (i : Fin m)
    (hs : 0 < s i) (hp : 0 < crossingProb cen s i) {δ : ℝ} (hδ : 0 ≤ δ) (small : δ ≤ s i)
    (close : ((cen' i).1 - (cen i).1)^2 + ((cen' i).2 - (cen i).2)^2 ≤ δ^2) :
    |crossingProb cen' s i - crossingProb cen s i| ≤ δ / s i ∧
    |capMean cen' s o i - capMean cen s o i| ≤ 2 * (δ / s i) / crossingProb cen s i := by
  have c := cost_move hs hδ small close
  refine ⟨(crossingProb_move cen cen' s i hs.ne').trans c,
    (capMean_move cen cen' s o i hs.ne' hp).trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) hp.le

end MostLikelyDelaunay.HullRoundCap
