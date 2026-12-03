-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.FieldLaw
import MostLikelyDelaunay.FieldResponse

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FieldComparison

open BlockLaw CellTests FieldLaw FieldResponse LocalMeans Pattern

theorem phase_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ) (g : LinearCycle ι) (d : ι) (θ : ℝ) :
    normalized μ (withField g d θ) (fun _ => true) -
        normalized μ (withField g d θ) (fun _ => false) =
      2 * ∫ z, window μ g d θ z * (∏ i ∈ Finset.univ.erase d,
        factor μ (withField g d 0) (fun _ => true) i z) ∂sharedLaw μ := by
  let pos : ι → Bool := fun _ => true
  let M (a : ℝ) := withField g d a
  have rev : normalized μ (M θ) (fun _ => false) = normalized μ (M (-θ)) pos :=
    congrArg (fun t : ℝ => (2:ℝ)^Fintype.card ι * t) (field_reversal μ hsym g d θ (fun _ => false))
  change normalized μ (M θ) pos - normalized μ (M θ) (fun _ => false) = _
  rw [rev, normalized_eq_integral, normalized_eq_integral,
    ← integral_sub (integrable_factors μ (M θ) pos Finset.univ) (integrable_factors μ (M (-θ)) pos Finset.univ),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  let rest := ∏ i ∈ Finset.univ.erase d, factor μ (M 0) pos i z
  have split (a : ℝ) : (∏ i, factor μ (M a) pos i z) = rest * factor μ (M a) pos d z := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ d)]
    apply congrArg (· * _)
    apply Finset.prod_congr rfl
    intro i hi
    simp [factor,level,M,withField,(Finset.mem_erase.mp hi).1]
  change (∏ i, factor μ (M θ) pos i z) - (∏ i, factor μ (M (-θ)) pos i z) =
    2*(window μ g d θ z * rest)
  rw [split, split]
  have hd (a : ℝ) : factor μ (M a) pos d z = 2*cdf μ (base g d z+a) := by
    simp [factor,level,M,withField,pos,signOf,base]
  rw [hd θ, hd (-θ)]
  unfold window
  rw [sub_eq_add_neg (base g d z) θ]
  ring

end MostLikelyDelaunay.FieldComparison
