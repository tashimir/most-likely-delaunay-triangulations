-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.PhaseProduct
import MostLikelyDelaunay.CycleEnvelope
import MostLikelyDelaunay.BiasCalibration

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.PhaseAffine

open FieldLaw FieldResponse CellTests

theorem selected_product {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → Bool → ℝ) (e err : V → ℝ) (S : Finset V) (M : ℝ)
    (henv : ∀ v z, |P v z-1| ≤ e v) (hgap : ∀ v, |P v true-P v false+2*M| ≤ err v) :
    |(∏ v, P v (decide (v ∈ S))) - ((∏ v, P v false)-2*M*S.card)| ≤
      (Real.exp (∑ v, e v)-1) * (2*|M| * S.card + ∑ v ∈ S, err v) + ∑ v ∈ S, err v := by
  classical
  let f (v : V) := P v (decide (v ∈ S))
  let b (v : V) := P v false
  let d (v : V) := P v true-b v
  have delta (v : V) : f v-b v = if v ∈ S then d v else 0 := by
    by_cases hv : v ∈ S <;> simp [f,b,d,hv]
  have total : (∑ v, (f v-b v)) = ∑ v ∈ S, d v := by simp [delta]
  have mass : (∑ v, |f v-b v|) = ∑ v ∈ S, |d v| := by
    simp only [delta, apply_ite abs, abs_zero, ← Finset.sum_filter]; simp
  have hsum : |(∑ v ∈ S, d v)+2*M*S.card| ≤ ∑ v ∈ S, err v := by
    have e : (∑ v ∈ S, (d v+2*M)) = (∑ v ∈ S, d v)+2*M*S.card := by
      rw [Finset.sum_add_distrib]; simp; ring
    rw [← e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => hgap v)
  have hmass : (∑ v ∈ S, |d v|) ≤ 2*|M| * S.card + ∑ v ∈ S, err v := by
    calc
      _ ≤ ∑ v ∈ S, (2*|M|+err v) := Finset.sum_le_sum fun v _ => by
        have he := hgap v
        change |d v+2*M| ≤ _ at he
        have bound' := abs_sub_le (d v+2*M) 0 (2*M)
        rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at bound'
        linarith only [bound',he]
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  have hd : 0 ≤ Real.exp (∑ v, e v)-1 := sub_nonneg.mpr (Real.one_le_exp
    (Finset.sum_nonneg fun v _ => (abs_nonneg _).trans (henv v false)))
  have h := PhaseProduct.linearize f b e (fun v => henv v _) (fun v => henv v false)
  rw [mass,total] at h
  change |(∏ v, f v)-((∏ v, b v)-2*M*S.card)| ≤ _
  have eqn : (∏ v, f v)-((∏ v, b v)-2*M*S.card) =
      ((∏ v, f v)-(∏ v, b v)-∑ v ∈ S, d v)+((∑ v ∈ S, d v)+2*M*S.card) := by ring
  rw [eqn]
  exact (abs_add_le _ _).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left hmass hd)) hsum)

theorem phase_deviation {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : LinearCycle ι) (d : ι) (lam : ℝ) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x-LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hsmall : Real.exp (12*C*Fintype.card ι*Truncation.mean μ t) ≤ 3/2) :
    |normalized μ (withField g d (-lam)) (fun _ => true) -
      normalized μ (withField g d (-lam)) (fun _ => false) + 2*bias μ g d lam| ≤
        72*C*G*Fintype.card ι*Truncation.mean μ t*|lam| := by
  have h := FieldGap.phase_gap_linear μ hsym g d (-lam) hp hLip hG ht hC hCG hGC hbc hsmall
  rw [BiasCalibration.bias_odd μ hsym g d lam, mul_neg, sub_neg_eq_add, abs_neg] at h
  exact h

end MostLikelyDelaunay.PhaseAffine
