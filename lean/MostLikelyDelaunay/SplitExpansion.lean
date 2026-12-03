-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.BridgeTerms
import Mathlib.Algebra.BigOperators.Ring.Finset

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.SplitExpansion

open BridgeTerms

variable {ι β : Type*}

theorem prod_responses_eq_sum_terms [DecidableEq ι] (μ : Measure ℝ) (F : ℝ → ℝ)
    (B C : β → ι) (a' b' c' : β → ℝ) (pred : ι → ι) (a b c θ : ι → ℝ)
    (I : Finset ι) (X : Finset β) (z : (ι → ℝ) × (ι → ℝ)) :
    ((∏ i ∈ I, (2 * F (a i * z.1 i + b i * z.1 (pred i) + c i * z.2 i + θ i) - 1)) *
      ∏ x ∈ X, Bridge.response μ (a' x) (b' x) (c' x) (z.2 (B x), z.2 (C x))) =
      ∑ K ∈ I.powerset, term μ B C a' b' c' (correction F pred a b c θ)
        (mainPart F a) K (I \ K) X z := by
  unfold term
  rw [← Finset.sum_mul, ← Finset.prod_add]
  simp only [correction, sub_add_cancel]

private theorem prod_norm_bound {κ : Type*} (S : Finset κ) (f : κ → ℝ) (d : ℝ)
    (h : ∀ i ∈ S, ‖f i‖ ≤ d) : ‖∏ i ∈ S, f i‖ ≤ d ^ S.card := by
  calc
    ‖∏ i ∈ S, f i‖ ≤ ∏ i ∈ S, ‖f i‖ := S.norm_prod_le f
    _ ≤ ∏ _i ∈ S, d := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h
    _ = _ := by simp

theorem integrable_cdf_term {Ω : Measure ((ι → ℝ) × (ι → ℝ))} [IsFiniteMeasure Ω]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℝ → ℝ)
    (hF : Measurable F) (hbF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (B C : β → ι) (a' b' c' : β → ℝ) (pred : ι → ι) (a b c θ : ι → ℝ)
    (K H : Finset ι) (X : Finset β) :
    Integrable (term μ B C a' b' c' (correction F pred a b c θ) (mainPart F a) K H X) Ω := by
  let m := fun i (z : (ι → ℝ) × (ι → ℝ)) => mainPart F a i z.1
  let d := fun i (z : (ι → ℝ) × (ι → ℝ)) => correction F pred a b c θ i z.1 (z.2 i)
  let g := fun x (z : (ι → ℝ) × (ι → ℝ)) =>
    Bridge.response μ (a' x) (b' x) (c' x) (z.2 (B x), z.2 (C x))
  have hs : Measurable Bridge.testSign :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
  have hgs (x : β) : Measurable (g x) := by
    have h : Measurable (fun z : ((ι → ℝ) × (ι → ℝ)) × (ℝ × ℝ) =>
        Bridge.testSign (a' x * z.2.1 + b' x * z.1.2 (B x) - c' x * z.1.2 (C x) - z.2.2)) :=
      hs.comp (by fun_prop)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hm (i : ι) : Measurable (m i) := by dsimp [m, mainPart]; fun_prop
  have hd (i : ι) : Measurable (d i) := by dsimp [d, correction, mainPart]; fun_prop
  have hunit (t : ℝ) : ‖2 * F t - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h0,h1⟩ := hbF t
    constructor <;> linarith
  refine (integrable_const (μ := Ω) ((2 : ℝ) ^ K.card)).mono' ?_ ?_
  · exact (((K.measurable_fun_prod (fun i _ => hd i)).mul
      (H.measurable_fun_prod (fun i _ => hm i))).mul
      (X.measurable_fun_prod (fun x _ => hgs x))).aestronglyMeasurable
  · filter_upwards with z
    have h1 : ‖∏ i ∈ K, d i z‖ ≤ (2 : ℝ)^K.card := by
      apply prod_norm_bound
      intro i _
      change ‖(2 * F _ - 1) - (2 * F _ - 1)‖ ≤ 2
      have hleft := hunit (a i * z.1 i + b i * z.1 (pred i) + c i * z.2 i + θ i)
      have hright := hunit (a i * z.1 i)
      exact (norm_sub_le _ _).trans (by linarith only [hleft, hright])
    have h2 : ‖∏ i ∈ H, m i z‖ ≤ 1 := by
      simpa using prod_norm_bound H (fun i => m i z) 1 (fun i _ => hunit _)
    have h3 : ‖∏ x ∈ X, g x z‖ ≤ 1 := by
      suffices hb : ∀ x ∈ X, ‖g x z‖ ≤ 1 by
        simpa using prod_norm_bound X (fun x => g x z) 1 hb
      intro x _
      have hs1 (t : ℝ) : ‖Bridge.testSign t‖ ≤ 1 := by
        unfold Bridge.testSign
        split_ifs <;> simp
      simpa [g, Bridge.response] using
        (norm_integral_le_of_norm_le_const (μ := μ.prod μ) (C := 1)
          (f := fun q : ℝ × ℝ => Bridge.testSign (a' x * q.1 + b' x * z.2 (B x)
            - c' x * z.2 (C x) - q.2)) (Filter.Eventually.of_forall fun _ => hs1 _))
    change ‖((∏ i ∈ K, d i z) * ∏ i ∈ H, m i z) * ∏ x ∈ X, g x z‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (((2 : ℝ)^K.card) * 1) * 1 :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
      _ = _ := by simp

theorem integral_responses_eq_sum_terms [DecidableEq ι] {Ω : Measure ((ι → ℝ) × (ι → ℝ))} [IsFiniteMeasure Ω]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℝ → ℝ)
    (hF : Measurable F) (hbF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (B C : β → ι) (a' b' c' : β → ℝ) (pred : ι → ι) (a b c θ : ι → ℝ)
    (I : Finset ι) (X : Finset β) :
    (∫ z, ((∏ i ∈ I, (2 * F (a i * z.1 i + b i * z.1 (pred i) + c i * z.2 i + θ i) - 1)) *
      ∏ x ∈ X, Bridge.response μ (a' x) (b' x) (c' x) (z.2 (B x), z.2 (C x))) ∂Ω) =
      ∑ K ∈ I.powerset, ∫ z, term μ B C a' b' c' (correction F pred a b c θ)
        (mainPart F a) K (I \ K) X z ∂Ω := by
  simp_rw [prod_responses_eq_sum_terms μ F B C a' b' c' pred a b c θ I X]
  exact integral_finsetSum _ (fun _ _ => integrable_cdf_term μ F hF hbF B C a' b' c' pred a b c θ _ _ _)

end MostLikelyDelaunay.SplitExpansion
