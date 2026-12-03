-- Supports "Bounded responses and weight bounds" in the paper.
import MostLikelyDelaunay.UniformWeights
import MostLikelyDelaunay.UniformDensity

open MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.ScalarWeights

theorem weight_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {G C₀ : ℝ}
    (gm : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hcap : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hC : 0 < C₀) :
    ∃ r t₁ : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < t₁ ∧ t₁ < 1/4 ∧
      UniformWeights.Bounds μ C₀ (∫ x, g x ^ 2) r G t₁ := by
  obtain ⟨r, hr, hr', hw⟩ := UniformDensity.uniform_window μ gm h0 hcap hlaw
  let _ : NullSingletonClass μ :=
    ⟨fun x => by rw [hlaw]; exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  have hG := (h0 0).trans (hcap 0)
  have dom := DensityNormalization.domination μ g hlaw hcap
  have lip : LipschitzWith ⟨G,hG⟩ (LocalMeans.cdf μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, Real.dist_eq]
    exact Truncation.cdf_lipschitz_of_domination μ hG dom u v
  obtain ⟨t₁, ht, ht', bounds⟩ := UniformWeights.of_windows μ hsym lip.continuous hC hr hw
  rw [(DensityNormalization.square_normalization μ g gm h0 hcap hlaw).1] at bounds
  exact ⟨r, t₁, hr, hr', ht, ht', bounds⟩

theorem weight_bounds_of_ae_cap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : ℝ → ENNReal) (hw : AEMeasurable w volume) {G C₀ : ℝ} (hG : 0 ≤ G)
    (hcap : ∀ᵐ x ∂(volume : Measure ℝ), w x ≤ ENNReal.ofReal G) (hlaw : μ = volume.withDensity w)
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hC : 0 < C₀) :
    ∃ J r t₁ : ℝ, 0 < J ∧ J ≤ G ∧ 0 < r ∧ r ≤ 1/2 ∧ 0 < t₁ ∧ t₁ < 1/4 ∧
      UniformWeights.Bounds μ C₀ J r G t₁ := by
  obtain ⟨g, gm, hg, _, rep⟩ := DensityNormalization.bounded_representative w hw hG hcap
  have g0 := fun x => (hg x).1
  have gG := fun x => (hg x).2
  have J := DensityNormalization.square_normalization μ g gm g0 gG (hlaw.trans rep)
  rw [J.1] at J
  obtain ⟨r, t₁, hr, hr', ht, ht', bounds⟩ := weight_bounds μ gm g0 gG (hlaw.trans rep) hsym hC
  exact ⟨_, r, t₁, J.2.1, J.2.2, hr, hr', ht, ht', bounds⟩

end MostLikelyDelaunay.ScalarWeights
