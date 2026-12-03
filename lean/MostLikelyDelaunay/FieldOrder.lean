-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.FieldComparison

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FieldOrder

open CellTests FieldResponse FieldLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pattern_monotonicity (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι)
    (d : ι) (s : ι → Bool) {θ φ : ℝ} (h : θ ≤ φ) :
    (s d = true → normalized μ (withField g d θ) s ≤ normalized μ (withField g d φ) s) ∧
    (s d = false → normalized μ (withField g d φ) s ≤ normalized μ (withField g d θ) s) := by
  let M := withField g d
  have other (x : CycleNoise ι) (i : ι) (hi : i ≠ d) :
      (M θ).positive x i = (M φ).positive x i := by simp [M,withField,LinearCycle.positive,LinearCycle.value,hi]
  have le (x : CycleNoise ι) : (M θ).value x d ≤ (M φ).value x d := by
    simpa [M,withField,LinearCycle.value] using h
  have pos (x : CycleNoise ι) (p : (M θ).positive x d = true) : (M φ).positive x d = true := by
    have hθ : 0 < (M θ).value x d := by simpa [LinearCycle.positive] using p
    simp [LinearCycle.positive, lt_of_lt_of_le hθ (le x)]
  have neg (x : CycleNoise ι) (p : (M φ).positive x d = false) : (M θ).positive x d = false := by
    have hφ : (M φ).value x d ≤ 0 := by simpa [LinearCycle.positive] using p
    simp [LinearCycle.positive, not_lt.mpr ((le x).trans hφ)]
  constructor
  · intro sd
    apply mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
    intro x px
    change (M θ).positive x = s at px
    change (M φ).positive x = s
    funext i
    by_cases hi : i = d
    · subst i; exact (pos x ((congrFun px d).trans sd)).trans sd.symm
    · exact (other x i hi).symm.trans (congrFun px i)
  · intro sd
    apply mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
    intro x px
    change (M φ).positive x = s at px
    change (M θ).positive x = s
    funext i
    by_cases hi : i = d
    · subst i; exact (neg x ((congrFun px d).trans sd)).trans sd.symm
    · exact (other x i hi).trans (congrFun px i)

theorem constant_phases_order (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ) (g : LinearCycle ι)
    (d : ι) {θ : ℝ} (h : 0 ≤ θ) :
    normalized μ (withField g d θ) (fun _ => false) ≤ normalized μ (withField g d θ) (fun _ => true) := by
  have e := field_reversal μ hsym g d θ (fun _ => false)
  have rev : normalized μ (withField g d θ) (fun _ => false) =
      normalized μ (withField g d (-θ)) (fun _ => true) := by
    unfold normalized
    rw [e]
    rfl
  rw [rev]
  exact (pattern_monotonicity μ g d (fun _ => true) (show -θ ≤ θ by linarith)).1 rfl

theorem constant_phases_order_nonpos (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ) (g : LinearCycle ι)
    (d : ι) {θ : ℝ} (h : θ ≤ 0) :
    normalized μ (withField g d θ) (fun _ => true) ≤ normalized μ (withField g d θ) (fun _ => false) := by
  have e := field_reversal μ hsym g d θ (fun _ => false)
  have rev : normalized μ (withField g d θ) (fun _ => false) =
      normalized μ (withField g d (-θ)) (fun _ => true) := by
    unfold normalized
    rw [e]
    rfl
  rw [rev]
  exact (pattern_monotonicity μ g d (fun _ => true) (show θ ≤ -θ by linarith)).1 rfl

end MostLikelyDelaunay.FieldOrder
