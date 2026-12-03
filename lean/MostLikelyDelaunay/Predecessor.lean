-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.SplitExpansion
import MostLikelyDelaunay.Parity

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Predecessor

open BridgeTerms

private def realNeg : ℝ ≃ᵐ ℝ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

private def coordinate {ι : Type*} [DecidableEq ι] (q i : ι) : ℝ ≃ᵐ ℝ :=
  if i = q then realNeg else MeasurableEquiv.refl ℝ

private def flip {ι : Type*} [DecidableEq ι] (q : ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight (coordinate q)

private theorem flip_apply {ι : Type*} [DecidableEq ι] (q i : ι) (u : ι → ℝ) :
    flip q u i = if i = q then -u i else u i := by
  change coordinate q i (u i) = _
  by_cases h : i = q
  · simp [coordinate, h, realNeg]
  · simp [coordinate, h]

private theorem flip_preserves {ι : Type*} [DecidableEq ι] [Fintype ι] (q : ι)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    MeasurePreserving (flip q) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  apply measurePreserving_pi (fun _ => μ) (fun _ => μ) (f := fun i => ⇑(coordinate q i))
  intro i
  by_cases h : i = q
  · simpa [coordinate, h, realNeg] using hsym
  · simp [coordinate, h]
    exact MeasurePreserving.id μ

theorem unmatched_main_cancels {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (F : ℝ → ℝ) (hF : Measurable F) (hbF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (hodd : ∀ t, 2 * F (-t) - 1 = -(2 * F t - 1))
    (B C : β → ι) (a' b' c' : β → ℝ) (pred : ι → ι) (a b c θ : ι → ℝ)
    (K H : Finset ι) (X : Finset β) {q : ι} (hq : q ∈ H)
    (hdis : Disjoint K H) (hpred : ∀ i ∈ K, pred i ≠ q) :
    let π := Measure.pi fun _ : ι => μ
    let T := term μ B C a' b' c' (correction F pred a b c θ) (mainPart F a) K H X
    Integrable T (π.prod π) ∧ (∫ z, T z ∂π.prod π) = 0 := by
  dsimp only
  refine ⟨SplitExpansion.integrable_cdf_term μ F hF hbF B C a' b' c' pred a b c θ K H X, ?_⟩
  let π := Measure.pi fun _ : ι => μ
  let T := term μ B C a' b' c' (correction F pred a b c θ) (mainPart F a) K H X
  let R := (flip q).prodCongr (MeasurableEquiv.refl (ι → ℝ))
  have hp : MeasurePreserving R (π.prod π) (π.prod π) := (flip_preserves q μ hsym).prod (MeasurePreserving.id π)
  have hneg (z : (ι → ℝ) × (ι → ℝ)) : T (R z) = -T z := by
    let f := fun (u : ι → ℝ) (i : ι) => mainPart F a i u
    let d := fun (u : ι → ℝ) (i : ι) => correction F pred a b c θ i u (z.2 i)
    let u := z.1
    have hK : (∏ i ∈ K, d (flip q u) i) = ∏ i ∈ K, d u i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ q := fun heq => Finset.disjoint_left.mp hdis hi (heq ▸ hq)
      simp [d, correction, mainPart, flip_apply, hne, hpred i hi]
    have hmain : f (flip q u) q = -(f u q) := by
      simpa [f, mainPart, flip_apply, mul_neg] using hodd (a q * u q)
    have hrest : (∏ i ∈ H.erase q, f (flip q u) i) = ∏ i ∈ H.erase q, f u i := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [f, mainPart, flip_apply, (Finset.mem_erase.mp hi).1]
    change ((∏ i ∈ K, d (flip q u) i) * ∏ i ∈ H, f (flip q u) i) * _ =
      -(((∏ i ∈ K, d u i) * ∏ i ∈ H, f u i) * _)
    rw [show (R z).2 = z.2 from rfl]
    rw [hK, ← H.mul_prod_erase (f (flip q u)) hq, ← H.mul_prod_erase (f u) hq, hmain, hrest]
    ring
  have h := hp.integral_comp' T
  change (∫ z, T (R z) ∂π.prod π) = ∫ z, T z ∂π.prod π at h
  simp_rw [hneg] at h
  rw [integral_neg] at h
  change (∫ z, T z ∂π.prod π) = 0
  linarith

theorem cdf_unmatched_main_cancels {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (B C : β → ι) (a' b' c' : β → ℝ) (pred : ι → ι) (a b c θ : ι → ℝ)
    (K H : Finset ι) (X : Finset β) {q : ι} (hq : q ∈ H)
    (hdis : Disjoint K H) (hpred : ∀ i ∈ K, pred i ≠ q) :
    let π := Measure.pi fun _ : ι => μ
    let T := term μ B C a' b' c' (correction (LocalMeans.cdf μ) pred a b c θ)
      (mainPart (LocalMeans.cdf μ) a) K H X
    Integrable T (π.prod π) ∧ (∫ z, T z ∂π.prod π) = 0 := by
  apply unmatched_main_cancels μ hsym _ (LocalMeans.measurable_cdf μ) (LocalMeans.cdf_mem_unit μ)
    _ B C a' b' c' pred a b c θ K H X hq hdis hpred
  intro t
  rw [Parity.cdf_neg μ hsym t]
  ring

end MostLikelyDelaunay.Predecessor
