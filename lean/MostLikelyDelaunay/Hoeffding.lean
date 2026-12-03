-- Supports "Rounding Gaussian coordinates" in the paper.
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

namespace MostLikelyDelaunay.Hoeffding
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem finite_mgf {T : Type*} [Fintype T] (p f : T → ℝ)
    (hp : ∀ i, 0 ≤ p i) (sumP : ∑ i, p i = 1) {c : ℝ}
    (osc : ∀ i j, |f i-f j| ≤ c) (t : ℝ) :
    (∑ i, p i * Real.exp (t * (f i - ∑ j, p j*f j))) ≤ Real.exp (t^2*c^2/8) := by
  classical
  cases isEmpty_or_nonempty T with
  | inl h => simp at sumP
  | inr h =>
    let : MeasurableSpace T := ⊤
    let : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
    let μ : Measure T := Measure.sum fun i => (ENNReal.ofReal (p i)) • Measure.dirac i
    have normalized : ∑ i, ENNReal.ofReal (p i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),sumP,ENNReal.ofReal_one]
    let : IsProbabilityMeasure μ := ⟨by
      rw [show μ = _ from rfl,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
      simpa using normalized⟩
    have average (g : T → ℝ) : ∫ i, g i ∂μ = ∑ i, p i*g i := by
      change (∫ i, g i ∂Measure.sum (fun j => (ENNReal.ofReal (p j)) • Measure.dirac j)) = _
      rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top),tsum_fintype]
      simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
    obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    have hc := (abs_nonneg (f i-f i)).trans (osc i i)
    have interval : ∀ j, f j ∈ Set.Icc (f i) (f i+c) := by
      intro j
      exact ⟨least j (Finset.mem_univ j),by linarith only [(abs_le.mp (osc j i)).2]⟩
    have mg := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (measurable_of_countable f).aemeasurable
      (Filter.Eventually.of_forall interval)).mgf_le t
    rw [mgf,average f,average] at mg
    apply mg.trans_eq
    congr 1
    simp [Real.norm_eq_abs,abs_of_nonneg hc]
    ring

end MostLikelyDelaunay.Hoeffding
