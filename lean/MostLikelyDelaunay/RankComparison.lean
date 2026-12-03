-- Supports "Bounded responses and weight bounds" in the paper.
import MostLikelyDelaunay.Truncation
import MostLikelyDelaunay.Parity

open MeasureTheory Filter
open scoped Topology

namespace MostLikelyDelaunay.RankComparison

open LocalMeans

theorem strip (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hs : MeasurePreserving (fun x : ℝ => -x) μ μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {q : ℝ | |q| ≤ r} = 2*cdf μ r - 1 := by
  have hset : {q : ℝ | |q| ≤ r} = Set.Icc (-r) r := by ext q; change |q| ≤ r ↔ -r ≤ q ∧ q ≤ r; exact abs_le
  have hdiff : Set.Ioc (-r) r = Set.Iic r \ Set.Iic (-r) := by
    ext q; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]; tauto
  rw [hset, ← measureReal_congr (Ioc_ae_eq_Icc (μ := μ)), hdiff,
    measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]
  change cdf μ r - cdf μ (-r) = _
  rw [Parity.cdf_neg μ hs]; ring

theorem rank_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hs : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    (∫ u, (cdf μ |u| - 1/2) ∂μ) = 1/4 := by
  let A := {p : ℝ × ℝ | |p.2| ≤ |p.1|}
  have hm : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  let f := A.indicator (1 : ℝ × ℝ → ℝ)
  have hi : Integrable f (μ.prod μ) := (integrable_const (1:ℝ)).indicator hm
  have hn : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, |p.2| ≠ |p.1| := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl).2
    filter_upwards with u
    filter_upwards [μ.ae_ne u, μ.ae_ne (-u)] with q h₁ h₂
    exact fun e => (abs_eq_abs.mp e).elim h₁ h₂
  have hadd : (fun p => f p + f p.swap) =ᵐ[μ.prod μ] (fun _ => (1:ℝ)) := by
    filter_upwards [hn] with p h
    rcases lt_or_gt_of_ne h with h|h <;> simp [f,A,h.le,not_le.mpr h]
  have intA : (∫ p, f p ∂μ.prod μ) = 1/2 := by
    have hswap := integral_prod_swap (μ := μ) (ν := μ) f
    have hh := integral_congr_ae hadd
    have hi' : Integrable (fun p : ℝ × ℝ => f p.swap) (μ.prod μ) := hi.swap
    rw [integral_add hi hi', integral_const] at hh
    change (∫ p, f p.swap ∂μ.prod μ) = ∫ p, f p ∂μ.prod μ at hswap
    rw [hswap] at hh
    simp only [probReal_univ, smul_eq_mul, mul_one] at hh
    linarith
  have hfub : (∫ p, f p ∂μ.prod μ) = ∫ u, 2*(cdf μ |u| - 1/2) ∂μ := by
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with u
    change (∫ q, ({q : ℝ | |q| ≤ |u|}.indicator (1:ℝ → ℝ)) q ∂μ) = _
    rw [integral_indicator_one (measurableSet_le (by fun_prop) measurable_const), strip μ hs (abs_nonneg u)]
    ring
  rw [hfub, integral_const_mul] at intA
  linarith

theorem exists_rank_radius (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hs : MeasurePreserving (fun x : ℝ => -x) μ μ) (hc : Continuous (cdf μ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ a : ℝ, |a-1| ≤ δ →
      0 < a ∧ 1/8 ≤ ∫ u, (cdf μ (a* |u|) - 1/2) ∂μ := by
  let f (a u : ℝ) := cdf μ (a* |u|)-1/2
  have hc' : Continuous (fun a => ∫ u, f a u ∂μ) := by
    apply continuous_of_dominated (bound := fun _ => 1)
    · intro a; exact ((hc.comp (continuous_const.mul continuous_abs)).sub continuous_const).aestronglyMeasurable
    · intro a; filter_upwards with u
      obtain ⟨h₁,h₂⟩ := cdf_mem_unit μ (a* |u|)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
    · exact integrable_const (1 : ℝ)
    · filter_upwards with u
      exact (hc.comp (continuous_id.mul continuous_const)).sub continuous_const
  have h1 : (∫ u, f 1 u ∂μ) = 1/4 := by simpa [f] using rank_mean μ hs
  have hev : ∀ᶠ a in 𝓝 (1:ℝ), 1/8 < ∫ u, f a u ∂μ :=
    hc'.continuousAt.eventually (lt_mem_nhds (by change 1/8 < ∫ u, f 1 u ∂μ; rw [h1]; norm_num))
  obtain ⟨r,hr,hw⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (r/2) (1/2), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  intro a ha
  have hsmall := ha.trans (min_le_right _ _)
  have har : dist a 1 < r := by rw [Real.dist_eq]; linarith [ha.trans (min_le_left _ _)]
  exact ⟨by linarith [(abs_le.mp hsmall).1], (hw har).le⟩

end MostLikelyDelaunay.RankComparison
