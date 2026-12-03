-- Supports "Bounded responses and weight bounds" in the paper.
import MostLikelyDelaunay.CycleWeights
import MostLikelyDelaunay.BridgeWeights
import MostLikelyDelaunay.RankComparison
import MostLikelyDelaunay.WeightInstances

open MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.UniformWeights

open Truncation WeightInstances LocalDensityResponse

structure Bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (C₀ J r G t₁ : ℝ) : Prop where
  truncation : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s →
    mean μ t * mean μ s ≤ joint μ t s ∧ joint μ t s ≤ mean μ s
  cycle : ∀ {t ap a b c : ℝ}, 0 < t → t ≤ t₁ →
    |ap-1| ≤ C₀*t → |a-1| ≤ C₀*t → t/C₀ ≤ b → b ≤ C₀*t → |c| ≤ C₀*t →
    (11*J/12*min r (1/C₀))/2 * mean μ t ≤ CycleCoefficient.kappa μ ap a b c ∧
      CycleCoefficient.kappa μ ap a b c ≤ 2*max 1 (C₀*G)*mean μ t
  bridge : ∀ {t s a b c ax f e : ℝ}, 0 < s → s ≤ t → t ≤ t₁ →
    |a-1| ≤ C₀*t → |b| ≤ C₀*t → t/C₀ ≤ c → c ≤ C₀*t →
    |ax-1| ≤ C₀*s → |f| ≤ C₀*s → s/C₀ ≤ e → e ≤ C₀*s →
    4*(11*J/12*min r (1/C₀))^2*joint μ t s ≤ BridgeWeights.weight μ a b c ax f e ∧
      BridgeWeights.weight μ a b c ax f e ≤ 4*(max 1 (C₀*G))^2*joint μ t s
  field : ∀ {ι : Type} [Fintype ι] (g : CellTests.LinearCycle ι) (d : ι),
    g.predecessor d ≠ d → ∀ {t : ℝ}, 0 < t → t ≤ t₁ →
    |g.a d-1| ≤ C₀*t → |g.b d| ≤ C₀*t → |g.c d| ≤ C₀*t →
    Monotone (FieldResponse.bias μ g d) ∧
    (∀ θ, FieldResponse.bias μ g d (-θ) = -FieldResponse.bias μ g d θ) ∧
    (∀ θ θ', |FieldResponse.bias μ g d θ-FieldResponse.bias μ g d θ'| ≤ 2*G*|θ-θ'|) ∧
    (∀ θ, 0 ≤ θ → θ ≤ r → 11*J/6*θ ≤ FieldResponse.bias μ g d θ ∧
      FieldResponse.bias μ g d θ ≤ 13*J/6*θ) ∧
    (∀ θ, 0 ≤ θ → θ ≤ 4*r/5 → FieldResponse.bias μ g d (5*θ/4) ≤ 3/2*FieldResponse.bias μ g d θ)

theorem of_windows (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hF : Continuous (LocalMeans.cdf μ))
    {C₀ J r G : ℝ} (hC : 0 < C₀) (hr : 0 < r)
    (window : ∀ a b c : ℝ, |a-1| ≤ r → |b| ≤ r → |c| ≤ r →
      Nonempty (Window (affineLaw μ a b c) J r G)) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < 1/4 ∧ Bounds μ C₀ J r G t₁ := by
  obtain ⟨δ, hδ, _, rank⟩ := RankComparison.exists_rank_radius μ hsym hF
  let t₁ := min (min r δ / C₀) (1/8)
  have ht₁ : 0 < t₁ := lt_min (div_pos (lt_min hr hδ) hC) (by norm_num)
  have scale {t : ℝ} (ht : t ≤ t₁) : C₀*t ≤ min r δ := by
    have := ht.trans (min_le_left (min r δ / C₀) (1/8))
    simpa only [mul_comm t C₀] using (le_div_iff₀ hC).mp this
  have win {t a b c : ℝ} (ht : t ≤ t₁)
      (ha : |a-1| ≤ C₀*t) (hb : |b| ≤ C₀*t) (hc : |c| ≤ C₀*t) :=
    window a b c (ha.trans ((scale ht).trans (min_le_left ..)))
      (hb.trans ((scale ht).trans (min_le_left ..))) (hc.trans ((scale ht).trans (min_le_left ..)))
  have residualWin {t a b : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁)
      (ha : |a-1| ≤ C₀*t) (hb : |b| ≤ C₀*t) :
      Nonempty (Window (residualLaw μ a b) J r G) := by
    rw [residualLaw_eq_affine]
    exact win ht ha hb (by simpa using mul_nonneg hC.le ht0)
  refine ⟨t₁, ht₁, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  constructor
  · intro t s ht hs
    exact ⟨means_le_joint μ ht hs, joint_le_mean_right μ ht hs⟩
  · intro t ap a b c ht hbound hap ha hb hb' hc
    obtain ⟨W⟩ := residualWin ht.le hbound ha hc
    have rr := rank ap (hap.trans ((scale hbound).trans (min_le_right ..)))
    apply CycleWeights.kappa_bounds μ hsym ap a b c t _ _ rr.1.le rr.2 ht.le
    · exact mul_nonneg (by linarith [W.J_pos]) (le_min hr.le (by positivity))
    · intro y hy
      simpa only [clip, abs_of_nonneg hy] using projected_bounds μ hsym a c W hC ht.le hy hb hb'
  · intro t s a b c ax f e hs hst ht ha hb hc hc' hax hf he he'
    obtain ⟨W⟩ := residualWin (hs.le.trans hst) ht ha hb
    obtain ⟨W'⟩ := residualWin hs.le (hst.trans ht) hax hf
    exact BridgeWeights.weight_bounds_of_windows μ hsym a b c ax f e W W' hC
      (hs.le.trans hst) hs.le hc hc' he he'
  · intro ι _ g d hne t _ ht ha hb hc
    obtain ⟨W⟩ := win ht ha hb hc
    rw [← zeroLaw_eq_affine μ g d hne] at W
    let _ := atomless W
    exact ⟨BiasCalibration.bias_monotone μ g d, BiasCalibration.bias_odd μ hsym g d,
      BiasCalibration.bias_lipschitz μ g d W, fun _ => BiasCalibration.near_bounds μ hsym g d W,
      fun _ => BiasCalibration.ratio μ hsym g d W⟩

end MostLikelyDelaunay.UniformWeights
