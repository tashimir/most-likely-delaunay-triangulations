-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullLabelEvent
import MostLikelyDelaunay.HullCalibration

namespace MostLikelyDelaunay.HullScoreTransfer
open Set IncirclePolynomial HullFixedLabels HullGeometry HullSupport
open HullGaussianRegion MeasureTheory ProbabilityTheory HullAntiConcentration
open HullInside HullBands HullPolygon HullProductRegion
open HullLabelEvent HullCalibration HullScore HullDecoding

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

noncomputable def crossing {m : ℕ} (cen : Fin m → Point) (s : Fin m → ℝ) (i : Fin m) :=
  crosses (lower m i) (lower m (i.val+1)) (cen i) (s i)

noncomputable def crossingProb {m : ℕ} (cen : Fin m → Point) (s : Fin m → ℝ) (i : Fin m) :=
  standardPair.real (crossing cen s i)

noncomputable def capMean {m : ℕ} (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point) (i : Fin m) :=
  (∫ z in crossing cen s i, standardPair.real
    (Prod.mk z ⁻¹' randomCap (lower m i) (lower m (i.val+1)) (cen i) o (s i))
    ∂standardPair) / crossingProb cen s i

theorem fixed_score {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) (cen : Fin m→Point) (s : Fin m→ℝ)
    (positive : ∀i,0<s i) (o : Point) {c ℓ β : ℝ} (hℓ : 0≤ℓ) (hβ : 0≤β)
    (small : ℓ * weight a Finset.univ ≤ 1/8)
    (pe : ∀ i, |crossingProb cen s i - opening c ℓ a i| ≤ β)
    (we : ∀ i, |capMean cen s o i - ℓ*(a i:ℝ)| ≤ β)
    (q : ℕ) (hq : 0<q)
    (hx : ∀i, |(cen i).1-(middle m i).1| + |s i| *(q+2:ℝ) ≤ 1/(m+1:ℝ))
    (hy : ∀i, |(cen i).2-(middle m i).2| + |s i| *(q+2:ℝ) ≤ 1)
    (S : Finset (Fin m)) :
    let B := standardPair.real {y | o+y∈core m}
    let P := ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
      (labelEvent (pos m) cen s o S)
    |P - (∏ i, (1-opening c ℓ a i))*score B c (ℓ*weight a S)| ≤
      (m+2:ℝ)*((m:ℝ)/2^q) + 3*m*β := by
  intro B P
  let p := crossingProb cen s
  let v := capMean cen s o
  have phy : |P - pattern S p * (B + ∑ i∈S,v i)| ≤
      (S.card+2:ℝ)*(Measure.pi (fun _ : Fin m=>standardPair)).real (outside cen s) :=
    physical_probability hm cen s positive o S
  have guard := outside_probability cen s q hq hx hy
  have card : (S.card:ℝ) ≤ m := by exact_mod_cast (show S.card≤m by simpa using S.card_le_univ)
  have err := phy.trans (mul_le_mul (show (S.card+2:ℝ) ≤ m+2 by linarith) guard
    measureReal_nonneg (by positivity))
  have hp (i : Fin m) : p i ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hi (i : Fin m) : opening c ℓ a i ∈ Icc (0:ℝ) 1 := by
    unfold opening
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      linarith
  have bpos : 0≤B := measureReal_nonneg
  have bmax : B≤1 := measureReal_le_one
  have wsmall : weight a S ≤ weight a Finset.univ :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have total : |B + ∑ i∈S, ℓ*(a i:ℝ)| ≤ 2 := by
    have eqn : (∑ i∈S, ℓ*(a i:ℝ)) = ℓ*weight a S := by simp [weight, Finset.mul_sum]
    have wt : (weight a S:ℝ) ≤ weight a Finset.univ := by exact_mod_cast wsmall
    rw [eqn,abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left wt hℓ]
  have pflip (i : Fin m) : |opening c ℓ a i - p i| ≤ β := by
    rw [abs_sub_comm]; exact pe i
  have wflip (i : Fin m) : |ℓ*(a i:ℝ) - v i| ≤ β := by
    rw [abs_sub_comm]; exact we i
  have cal := calibration_error S hi hp pflip wflip hβ total
  have id := ideal_probability B c ℓ a S
  rw [←id]
  have tri := abs_sub_le P (pattern S p*(B+∑ i∈S,v i))
    (pattern S (opening c ℓ a)*(B+∑ i∈S,ℓ*(a i:ℝ)))
  rw [abs_sub_comm (pattern S p * _)] at tri
  simpa only [Fintype.card_fin] using tri.trans (add_le_add err cal)

end MostLikelyDelaunay.HullScoreTransfer
