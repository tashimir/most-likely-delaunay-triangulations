-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.Bridge
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BridgeTerms

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

private def negReal : ℝ ≃ᵐ ℝ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

private def onEndpoint (q r i : ι) : ℝ ≃ᵐ ℝ :=
  if i = q ∨ i = r then negReal else MeasurableEquiv.refl ℝ

private def flip (q r : ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight (onEndpoint q r)

private theorem flip_preserves {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (q r : ι) :
    MeasurePreserving (flip q r) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  apply measurePreserving_pi (fun _ => μ) (fun _ => μ) (f := fun i => ⇑(onEndpoint q r i))
  intro i
  by_cases hi : i = q ∨ i = r
  · simp [onEndpoint, hi]
    change MeasurePreserving (fun x : ℝ => -x) μ μ
    exact hsym
  · simp [onEndpoint, hi]
    exact MeasurePreserving.id μ

omit [Fintype ι] in
private theorem flip_at (q r : ι) (v : ι → ℝ) (i : ι) :
    flip q r v i = if i = q ∨ i = r then -v i else v i := by
  change onEndpoint q r i (v i) = _
  by_cases hi : i = q ∨ i = r
  · simp [onEndpoint, hi]
    rfl
  · simp [onEndpoint, hi]

noncomputable def term (μ : Measure ℝ) (B C : β → ι) (a b c : β → ℝ)
    (delta : ι → (ι → ℝ) → ℝ → ℝ) (main : ι → (ι → ℝ) → ℝ)
    (K H : Finset ι) (X : Finset β) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ((∏ i ∈ K, delta i z.1 (z.2 i)) * ∏ i ∈ H, main i z.1) *
    ∏ y ∈ X, Bridge.response μ (a y) (b y) (c y) (z.2 (B y), z.2 (C y))

def OtherEndpointsDisjoint (B C : β → ι) (X : Finset β) (x : β) : Prop :=
  ∀ y ∈ X, y ≠ x →
    (B y ≠ B x ∧ B y ≠ C x) ∧ (C y ≠ B x ∧ C y ≠ C x)

omit [Fintype ι] in
private theorem term_flips {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (B C : β → ι) (a b c : β → ℝ)
    (delta : ι → (ι → ℝ) → ℝ → ℝ) (main : ι → (ι → ℝ) → ℝ)
    (K H : Finset ι) (X : Finset β) {x : β} (hx : x ∈ X)
    (hB : B x ∉ K) (hC : C x ∉ K) (hd : OtherEndpointsDisjoint B C X x)
    (u v : ι → ℝ) :
    term μ B C a b c delta main K H X (u, flip (B x) (C x) v) =
      -term μ B C a b c delta main K H X (u,v) := by
  let v' := flip (B x) (C x) v
  let f := fun (t : ι → ℝ) (y : β) => Bridge.response μ (a y) (b y) (c y) (t (B y), t (C y))
  have hother {i : ι} (h1 : i ≠ B x) (h2 : i ≠ C x) : v' i = v i := by
    simp [v', flip_at, h1, h2]
  have hk : (∏ i ∈ K, delta i u (v' i)) = ∏ i ∈ K, delta i u (v i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hother (fun h => hB (h ▸ hi)) (fun h => hC (h ▸ hi))]
  have hrest : (∏ y ∈ X.erase x, f v' y) = ∏ y ∈ X.erase x, f v y := by
    apply Finset.prod_congr rfl
    intro y hy
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
    obtain ⟨⟨hBB, hBC⟩, hCB, hCC⟩ := hd y hmem hne
    simp only [f, hother hBB hBC, hother hCB hCC]
  have htarget : f v' x = - f v x := by
    simpa [f, v', flip_at] using Bridge.response_odd hsym (a x) (b x) (c x) (v (B x)) (v (C x))
  change ((∏ i ∈ K, delta i u (v' i)) * ∏ i ∈ H, main i u) * (∏ y ∈ X, f v' y) =
    -(((∏ i ∈ K, delta i u (v i)) * ∏ i ∈ H, main i u) * ∏ y ∈ X, f v y)
  rw [hk, ← X.mul_prod_erase (f v') hx, ← X.mul_prod_erase (f v) hx, hrest, htarget]
  ring

theorem unmatched_term_integral_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (B C : β → ι) (a b c : β → ℝ)
    (delta : ι → (ι → ℝ) → ℝ → ℝ) (main : ι → (ι → ℝ) → ℝ)
    (K H : Finset ι) (X : Finset β) {x : β} (hx : x ∈ X)
    (hB : B x ∉ K) (hC : C x ∉ K) (hd : OtherEndpointsDisjoint B C X x) :
    (∫ z, term μ B C a b c delta main K H X z
      ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)) = 0 := by
  let π := Measure.pi fun _ : ι => μ
  let F := (MeasurableEquiv.refl (ι → ℝ)).prodCongr (flip (B x) (C x))
  have hp : MeasurePreserving F (π.prod π) (π.prod π) :=
    (MeasurePreserving.id π).prod (flip_preserves hsym (B x) (C x))
  let T := term μ B C a b c delta main K H X
  have hT : (fun z => T (F z)) = fun z => -T z := by
    funext z
    exact term_flips hsym B C a b c delta main K H X hx hB hC hd z.1 z.2
  have h := hp.integral_comp' T
  rw [show (∫ z, T (F z) ∂π.prod π) = ∫ z, -T z ∂π.prod π from congrArg _ hT,
    integral_neg] at h
  change (∫ z, T z ∂π.prod π) = 0
  linarith

omit [Fintype ι] [DecidableEq ι] [DecidableEq β] in
theorem separate_of_one_bridge_per_cell (B C : β → ι)
    (hone : ∀ i y z, (i = B y ∨ i = C y) → (i = B z ∨ i = C z) → y = z)
    (X : Finset β) (x : β) : OtherEndpointsDisjoint B C X x := by
  intro y _ hne
  exact ⟨⟨fun e => hne (hone _ _ _ (Or.inl rfl) (Or.inl e)),
          fun e => hne (hone _ _ _ (Or.inl rfl) (Or.inr e))⟩,
         fun e => hne (hone _ _ _ (Or.inr rfl) (Or.inl e)),
         fun e => hne (hone _ _ _ (Or.inr rfl) (Or.inr e))⟩

private def BoundedMeasurable {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖f w‖ ≤ C

private theorem bm_mul {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun w => f w * g w) := by
  obtain ⟨hm, C, hC, h⟩ := hf
  obtain ⟨hn, D, hD, h'⟩ := hg
  refine ⟨hm.mul hn, C*D, mul_nonneg hC hD, fun w => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h w) (h' w) (norm_nonneg _) hC

private theorem bm_prod {Ω J : Type*} [MeasurableSpace Ω] (s : Finset J) (f : J → Ω → ℝ)
    (h : ∀ i ∈ s, BoundedMeasurable (f i)) : BoundedMeasurable (fun w => ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show BoundedMeasurable (fun _ : Ω => (1 : ℝ)) from
      ⟨measurable_const, 1, zero_le_one, fun _ => by simp⟩)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact bm_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def mainPart (F : ℝ → ℝ) (a : ι → ℝ) (i : ι) (u : ι → ℝ) : ℝ := 2 * F (a i * u i) - 1

def correction (F : ℝ → ℝ) (pred : ι → ι) (a b c θ : ι → ℝ)
    (i : ι) (u : ι → ℝ) (v : ℝ) : ℝ :=
  (2 * F (a i * u i + b i * u (pred i) + c i * v + θ i) - 1) - mainPart F a i u

private theorem response_bm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b c : ℝ) (e : Ω → ℝ × ℝ) (he : Measurable e) :
    BoundedMeasurable (fun z => Bridge.response μ a b c (e z)) := by
  have hm : Measurable Bridge.testSign :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
  have hf : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    Bridge.testSign (a * z.2.1 + b * z.1.1 - c * z.1.2 - z.2.2)) := hm.comp (by fun_prop)
  refine ⟨hf.stronglyMeasurable.integral_prod_right'.measurable.comp he, 1, zero_le_one, fun z => ?_⟩
  have hsgn (v : ℝ) : ‖Bridge.testSign v‖ ≤ 1 := by unfold Bridge.testSign; split_ifs <;> simp
  simpa [Bridge.response] using
    (norm_integral_le_of_norm_le_const (μ := μ.prod μ) (C := 1)
      (f := fun t : ℝ × ℝ => Bridge.testSign (a*t.1 + b*(e z).1 - c*(e z).2 - t.2))
      (Filter.Eventually.of_forall fun _ => hsgn _))

theorem cdf_unmatched_term_cancels (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (F : ℝ → ℝ)
    (hF : Measurable F) (hbound : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (B C : β → ι) (hone : ∀ i y z, (i = B y ∨ i = C y) → (i = B z ∨ i = C z) → y = z)
    (a' b' c' : β → ℝ) (pred : ι → ι) (a b c θ : ι → ℝ)
    (K H : Finset ι) (X : Finset β) {x : β} (hx : x ∈ X) (hB : B x ∉ K) (hC : C x ∉ K) :
    let T := term μ B C a' b' c' (correction F pred a b c θ) (mainPart F a) K H X
    let π := Measure.pi fun _ : ι => μ
    Integrable T (π.prod π) ∧ (∫ z, T z ∂π.prod π) = 0 := by
  dsimp only
  constructor
  · have h1 (t : ℝ) : ‖2 * F t - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h0, h1⟩ := hbound t
      constructor <;> linarith
    have hm (i : ι) : BoundedMeasurable (fun z : (ι → ℝ) × (ι → ℝ) => mainPart F a i z.1) := by
      refine ⟨?_, 1, zero_le_one, fun _ => h1 _⟩
      unfold mainPart
      fun_prop
    have hd (i : ι) : BoundedMeasurable
        (fun z : (ι → ℝ) × (ι → ℝ) => correction F pred a b c θ i z.1 (z.2 i)) := by
      refine ⟨?_, 2, by norm_num, fun z => ?_⟩
      · unfold correction mainPart
        fun_prop
      · unfold correction mainPart
        have hleft := h1 (a i * z.1 i + b i * z.1 (pred i) + c i * z.2 i + θ i)
        have hright := h1 (a i * z.1 i)
        exact (norm_sub_le _ _).trans (by linarith only [hleft, hright])
    have hb (y : β) := response_bm μ (a' y) (b' y) (c' y)
        (fun z : (ι → ℝ) × (ι → ℝ) => (z.2 (B y), z.2 (C y))) (by fun_prop)
    obtain ⟨hT, D, _, hD⟩ :=
      bm_mul (bm_mul (bm_prod K _ fun i _ => hd i) (bm_prod H _ fun i _ => hm i))
        (bm_prod X _ fun i _ => hb i)
    exact (integrable_const D).mono' hT.aestronglyMeasurable (Filter.Eventually.of_forall hD)
  · exact unmatched_term_integral_zero hsym B C a' b' c' _ _ K H X hx hB hC
      (separate_of_one_bridge_per_cell B C hone X x)

end MostLikelyDelaunay.BridgeTerms
