-- Supports "Uniform convergence of test densities" in the paper.
import MostLikelyDelaunay.DensityStability
import MostLikelyDelaunay.DensityNormalization
import MostLikelyDelaunay.MixtureDensity
import MostLikelyDelaunay.WeightInstances

open MeasureTheory

namespace MostLikelyDelaunay.UniformDensity

open DensityStability LocalDensityResponse WeightInstances

theorem uniform_window_of_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hcap : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (gi : Integrable g volume) (hdom : μ ≤ ENNReal.ofReal G • volume)
    (hJ : 0 < ∫ u, g u ∂μ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ a b c : ℝ, |a-1| ≤ r → |b| ≤ r → |c| ≤ r →
      Nonempty (Window (affineLaw μ a b c) (∫ u, g u ∂μ) r G) := by
  have hG : 0 ≤ G := (h0 0).trans (hcap _)
  have gb (x : ℝ) : |g x| ≤ G := by simpa [abs_of_nonneg (h0 x)] using hcap x
  have hc := continuousAt_density μ gm gi hG gb hdom
  have hJ' := hJ
  rw [← mixture_origin μ g] at hJ'
  obtain ⟨r,hr,hr',hn⟩ := window_of_continuous μ g hc hJ'
  rw [mixture_origin] at hn
  refine ⟨r,hr,hr',?_⟩
  intro a b c ha hb hcc
  let ρ := μ.prod (μ.prod μ)
  let shift (z : Shifts) := a*z.1+b*z.2.1+c*z.2.2
  let d (y : ℝ) := ∫ z, g (y+shift z) ∂ρ
  have hs : Measurable shift := by unfold shift; fun_prop
  have hdy (y : ℝ) : d y = mixture μ g ((y,a),(b,c)) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    change g (y + (a*z.1+b*z.2.1+c*z.2.2)) = g (y+a*z.1+b*z.2.1+c*z.2.2)
    apply congrArg g
    ring
  have hm : Measurable d := by
    have h : Measurable (fun x : ℝ × Shifts => g (x.1+shift x.2)) :=
      gm.comp (measurable_fst.add (hs.comp measurable_snd))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hbound (y : ℝ) : d y ≤ G := by
    have hgi : Integrable (fun z => g (y+shift z)) ρ :=
      (integrable_const G).mono' (gm.comp (measurable_const.add hs)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => gb (y+shift z))
    calc
      _ ≤ ∫ _ : Shifts, G ∂ρ := integral_mono hgi (integrable_const G) (fun z => hcap _)
      _ = G := by simp [ρ]
  refine ⟨⟨fun y => ENNReal.ofReal (d y), ENNReal.measurable_ofReal.comp hm,
    MixtureDensity.residual_density ρ μ g gm h0 hcap hlaw shift hs, hJ, hr, hG,
    Filter.Eventually.of_forall (fun y => ENNReal.ofReal_le_ofReal (hbound y)), ?_⟩⟩
  apply Filter.Eventually.of_forall
  intro y hy
  obtain ⟨hl,hu⟩ := hn y a b c hy ha hb hcc
  rw [hdy]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> linarith

theorem uniform_window (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hcap : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ a b c : ℝ, |a-1| ≤ r → |b| ≤ r → |c| ≤ r →
      Nonempty (Window (affineLaw μ a b c) (∫ u, g u ∂μ) r G) := by
  have gi := integrable_of_integral_eq_one (DensityNormalization.integral_density μ g gm h0 hlaw)
  have j := DensityNormalization.square_normalization μ g gm h0 hcap hlaw
  exact uniform_window_of_integrable μ gm h0 hcap hlaw gi
    (DensityNormalization.domination μ g hlaw hcap) j.2.1

end MostLikelyDelaunay.UniformDensity
