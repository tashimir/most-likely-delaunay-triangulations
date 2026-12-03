-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory

namespace MostLikelyDelaunay.Fiber

variable {ι S : Type*} [Fintype ι] [MeasurableSpace S]
  {P : ι → Type*} [∀ i, MeasurableSpace (P i)]

theorem private_integral_eq_prod (μ : (i : ι) → Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Finset ι) (g : (i : ι) → P i → ℝ) :
    (∫ u : (i : ι) → P i, ∏ i ∈ L, g i (u i) ∂Measure.pi μ) =
      ∏ i ∈ L, ∫ r, g i r ∂μ i := by
  classical
  let h (i : ι) (u : P i) := if i ∈ L then g i u else 1
  have hm (i : ι) : (∫ r, h i r ∂μ i) = if i ∈ L then ∫ r, g i r ∂μ i else 1 := by
    by_cases hi : i ∈ L <;> simp [h, hi]
  have hh := integral_fintype_prod_eq_prod (μ := μ) h
  simp_rw [hm] at hh
  simpa [h] using hh

omit [Fintype ι] in
private theorem integrable_bounded_prod {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    [IsFiniteMeasure m] (L : Finset ι) (f : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i z, ‖f i z‖ ≤ 1) :
    Integrable (fun z => ∏ i ∈ L, f i z) m := by
  classical
  have hmeas : Measurable (fun z => ∏ i ∈ L, f i z) := by fun_prop
  refine (integrable_const (μ := m) (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro z
  clear hmeas
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
      simpa only [Finset.prod_insert hi, norm_mul, one_mul] using
        (mul_le_mul (hb i z) ih (norm_nonneg _) zero_le_one)

theorem integrable_private_prod (μ : (i : ι) → Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Finset ι) (g : (i : ι) → P i → ℝ) (hm : ∀ i, Measurable (g i))
    (hb : ∀ i u, ‖g i u‖ ≤ 1) :
    Integrable (fun u : (i : ι) → P i => ∏ i ∈ L, g i (u i)) (Measure.pi μ) := by
  exact integrable_bounded_prod (Measure.pi μ) L (fun i u => g i (u i))
    (fun i => (hm i).comp (measurable_pi_apply i)) (fun i u => hb i (u i))

theorem integrable_joint_prod (ρ : Measure S) [IsFiniteMeasure ρ]
    (μ : (i : ι) → Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Finset ι) (f : (i : ι) → S × P i → ℝ) (hm : ∀ i, Measurable (f i))
    (hb : ∀ i z, ‖f i z‖ ≤ 1) :
    Integrable (fun z : S × ((i : ι) → P i) => ∏ i ∈ L, f i (z.1, z.2 i))
      (ρ.prod (Measure.pi μ)) := by
  exact integrable_bounded_prod (ρ.prod (Measure.pi μ)) L (fun i z => f i (z.1, z.2 i))
    (fun i => (hm i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    (fun i z => hb i (z.1, z.2 i))

theorem moment_eq_integral_responses (ρ : Measure S) [IsFiniteMeasure ρ]
    (μ : (i : ι) → Measure (P i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Finset ι) (f : (i : ι) → S × P i → ℝ) (hm : ∀ i, Measurable (f i))
    (hb : ∀ i z, ‖f i z‖ ≤ 1) :
    (∫ z : S × ((i : ι) → P i), ∏ i ∈ L, f i (z.1, z.2 i) ∂ρ.prod (Measure.pi μ)) =
      ∫ s, ∏ i ∈ L, (∫ u, f i (s, u) ∂μ i) ∂ρ := by
  rw [integral_prod _ (integrable_joint_prod ρ μ L f hm hb)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
    private_integral_eq_prod μ L (fun i u => f i (s, u)))

end MostLikelyDelaunay.Fiber
