-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.FieldGrid
import MostLikelyDelaunay.UniformDensity

open MeasureTheory

namespace MostLikelyDelaunay.FieldCandidates

open CellTests BiasCalibration FieldResponse FieldGrid

theorem calibrated_of_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {f : ℝ → ℝ} {G : ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hG : ∀ x, f x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ {ι : Type*} [Fintype ι] (g : LinearCycle ι) (d : ι),
      g.predecessor d ≠ d → |g.a d-1| ≤ r → |g.b d| ≤ r → |g.c d| ≤ r →
      ∀ s : ℕ, 2 ≤ s → ∀ w : ℝ, 0 < w →
      2*G*(dyadicStart s : ℝ) < 7/5*w →
      7/5*w ≤ 11*(∫ x, f x ∂μ)/6 * min (4*r/5) (1/4) →
      ∃ k ≤ 4*s, 0 < k ∧ field (dyadicStart s) k < 5/16 ∧
        (∀ i < k, field (dyadicStart s) i < 1/4 ∧ bias μ g d (field (dyadicStart s) i) < 7/5*w) ∧
        7/5*w ≤ bias μ g d (field (dyadicStart s) k) ∧
        bias μ g d (field (dyadicStart s) k) < 21/10*w ∧
        bias μ g d (field (dyadicStart s) k) < 13/5*w := by
  have : NullSingletonClass μ := by
    rw [hlaw]
    exact ⟨fun x => withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  obtain ⟨r, hr, hhalf, hull⟩ := UniformDensity.uniform_window μ hm h0 hG hlaw
  refine ⟨r,hr,hhalf,?_⟩
  intro ι inst g d hd ha hb hc s hs w hw hstart hsmall
  obtain ⟨H⟩ := hull (g.a d) (g.b d) (g.c d) ha hb hc
  rw [← WeightInstances.zeroLaw_eq_affine μ g d hd] at H
  obtain ⟨K,hsize,hK,hprev,hall⟩ := exists_dyadic_stop s hs
  have hq : 0 ≤ dyadicStart s := by unfold dyadicStart; positivity
  obtain ⟨k,hk,hpos,hprior,hlo,hup,hhi⟩ := exists_calibrated μ hsym g d H hq hw
    hstart hsmall K (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hK)
  exact ⟨k,hk.trans hsize,hpos,hall k hk,fun i hi => ⟨hprev i (lt_of_lt_of_le hi hk),hprior i hi⟩,hlo,hup,hhi⟩

private theorem bias_integral {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : LinearCycle ι) (d : ι) (θ : ℝ) :
    bias μ g d θ = ∫ y, Bridge.testSign (θ-y) ∂zeroLaw μ g d := by
  have hw : Measurable (fun y : ℝ => Bridge.testSign (θ-y)) :=
    LocalMeans.measurable_testSign.comp (measurable_const.sub measurable_id)
  have hm : Measurable (BiasCalibration.residual g d) := by unfold BiasCalibration.residual base; fun_prop
  unfold zeroLaw
  rw [integral_map hm.aemeasurable hw.aestronglyMeasurable]
  unfold bias
  apply integral_congr_ae
  filter_upwards with x
  apply congrArg Bridge.testSign
  unfold BiasCalibration.residual
  ring

theorem bias_eq_of_coefficients {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι) (h : LinearCycle κ)
    (d : ι) (e : κ) (hd : g.predecessor d ≠ d) (he : h.predecessor e ≠ e)
    (ha : g.a d = h.a e) (hb : g.b d = h.b e) (hc : g.c d = h.c e) (θ : ℝ) :
    bias μ g d θ = bias μ h e θ := by
  have equalLaw : zeroLaw μ g d = zeroLaw μ h e := by
    rw [WeightInstances.zeroLaw_eq_affine μ g d hd, WeightInstances.zeroLaw_eq_affine μ h e he, ha,hb,hc]
  rw [bias_integral μ g d, bias_integral μ h e, equalLaw]

end MostLikelyDelaunay.FieldCandidates
