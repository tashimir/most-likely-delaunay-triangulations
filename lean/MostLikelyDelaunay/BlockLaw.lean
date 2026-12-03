-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.CellTests
import MostLikelyDelaunay.Fiber
import MostLikelyDelaunay.LocalMeans
import MostLikelyDelaunay.SplitExpansion

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BlockLaw

variable {ι β : Type*} [Fintype ι] [Fintype β]

abbrev Shared (ι : Type*) := (ι → ℝ) × (ι → ℝ)
abbrev Private (ι β : Type*) := (ι → ℝ) × (β → ℝ × ℝ)

structure Bridges (ι β : Type*) where
  left : β → ι
  right : β → ι
  a : β → ℝ
  b : β → ℝ
  c : β → ℝ

def level (g : CellTests.LinearCycle ι) (z : Shared ι) (i : ι) : ℝ :=
  g.a i * z.1 i + g.b i * z.1 (g.predecessor i) + g.c i * z.2 i + g.field i

omit [Fintype ι] in

theorem level_sub_private (g : CellTests.LinearCycle ι) (z : Shared ι) (q : ι → ℝ) (i : ι) :
    level g z i - q i = g.value (z, q) i := by
  unfold level CellTests.LinearCycle.value
  ring

noncomputable def privateLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure (Private ι β) :=
  (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : β => μ.prod μ)

noncomputable def sharedLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure (Shared ι) :=
  (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (privateLaw (ι := ι) (β := β) μ) := by unfold privateLaw; infer_instance

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sharedLaw (ι := ι) μ) := by unfold sharedLaw; infer_instance

noncomputable def bridgeValue (h : Bridges ι β) (x : β) (z : Shared ι) (r : ℝ × ℝ) : ℝ :=
  h.a x * r.1 + h.b x * z.2 (h.left x) - h.c x * z.2 (h.right x) - r.2

noncomputable def raw (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (I : Finset ι) (X : Finset β) (v : Shared ι × Private ι β) : ℝ :=
  (∏ i ∈ I, Bridge.testSign (level g v.1 i - v.2.1 i)) *
    ∏ x ∈ X, Bridge.testSign (bridgeValue h x v.1 (v.2.2 x))

noncomputable def responses (μ : Measure ℝ) (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (I : Finset ι) (X : Finset β) (z : Shared ι) : ℝ :=
  (∏ i ∈ I, (2 * LocalMeans.cdf μ (level g z i) - 1)) *
    ∏ x ∈ X, Bridge.response μ (h.a x) (h.b x) (h.c x) (z.2 (h.left x), z.2 (h.right x))

private theorem prod_sign_bound {J : Type*} (S : Finset J) (f : J → ℝ) :
    (∏ j ∈ S, ‖Bridge.testSign (f j)‖) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => LocalMeans.norm_testSign_le_one (f j))

theorem raw_integrable (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (I : Finset ι) (X : Finset β) :
    Integrable (raw g h I X) (ρ.prod (privateLaw (ι := ι) (β := β) μ)) := by
  unfold privateLaw
  have hm : Measurable (raw g h I X) := by
    apply Measurable.mul
    · apply Finset.measurable_fun_prod
      intro i _
      apply LocalMeans.measurable_testSign.comp
      unfold level
      fun_prop
    · apply Finset.measurable_fun_prod
      intro x _
      apply LocalMeans.measurable_testSign.comp
      unfold bridgeValue
      fun_prop
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with v
  unfold raw
  rw [norm_mul, norm_prod, norm_prod]
  exact (mul_le_mul (prod_sign_bound I _) (prod_sign_bound X _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem raw_integrable_at (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (I : Finset ι) (X : Finset β) (z : Shared ι) :
    Integrable (fun r => raw g h I X (z, r)) (privateLaw μ) := by
  let f := fun i (q : ℝ) => Bridge.testSign (level g z i - q)
  let b := fun x (r : ℝ × ℝ) => Bridge.testSign (bridgeValue h x z r)
  change Integrable (fun r : Private ι β => (∏ i ∈ I, f i (r.1 i)) * ∏ x ∈ X, b x (r.2 x))
    ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : β => μ.prod μ))
  apply Integrable.mul_prod (f := fun (q : ι → ℝ) => ∏ i ∈ I, f i (q i))
    (g := fun (w : β → ℝ × ℝ) => ∏ x ∈ X, b x (w x))
  · apply Fiber.integrable_private_prod (fun _ : ι => μ) I f
    · intro i
      exact LocalMeans.measurable_testSign.comp (measurable_const.sub measurable_id)
    · exact fun i r => LocalMeans.norm_testSign_le_one _
  · apply Fiber.integrable_private_prod (fun _ : β => μ.prod μ) X b
    · intro x
      apply LocalMeans.measurable_testSign.comp
      change Measurable (fun r : ℝ × ℝ => h.a x * r.1 + h.b x * z.2 (h.left x) -
        h.c x * z.2 (h.right x) - r.2)
      fun_prop
    · exact fun x r => LocalMeans.norm_testSign_le_one _

theorem private_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (I : Finset ι) (X : Finset β) (z : Shared ι) :
    (∫ r, raw g h I X (z, r) ∂privateLaw μ) = responses μ g h I X z := by
  let f := fun i (q : ℝ) => Bridge.testSign (level g z i - q)
  let b := fun x (r : ℝ × ℝ) => Bridge.testSign (bridgeValue h x z r)
  change (∫ r : Private ι β, (∏ i ∈ I, f i (r.1 i)) * ∏ x ∈ X, b x (r.2 x)
    ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : β => μ.prod μ)) = _
  rw [integral_prod_mul (fun (q : ι → ℝ) => ∏ i ∈ I, f i (q i)) (fun (r : β → ℝ × ℝ) => ∏ x ∈ X, b x (r x)),
    Fiber.private_integral_eq_prod (fun _ : ι => μ) I f,
    Fiber.private_integral_eq_prod (fun _ : β => μ.prod μ) X b]
  unfold responses
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact LocalMeans.integral_cell_eq_cdf μ (level g z i)

theorem moment_eq_responses (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (I : Finset ι) (X : Finset β) :
    (∫ v, raw g h I X v ∂ρ.prod (privateLaw μ)) = ∫ z, responses μ g h I X z ∂ρ := by
  rw [integral_prod _ (raw_integrable ρ μ g h I X)]
  exact integral_congr_ae (Filter.Eventually.of_forall (private_moment μ g h I X))

theorem moment_on_shared_event (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (I : Finset ι) (X : Finset β)
    (A : Set (Shared ι)) :
    (∫ v in A ×ˢ Set.univ, raw g h I X v ∂ρ.prod (privateLaw μ)) =
      ∫ z in A, responses μ g h I X z ∂ρ := by
  rw [setIntegral_prod _ (raw_integrable ρ μ g h I X).integrableOn]
  simp only [Measure.restrict_univ]
  exact integral_congr_ae (Filter.Eventually.of_forall (private_moment μ g h I X))

theorem moment_eq_sum_terms [DecidableEq ι] (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (I : Finset ι) (X : Finset β) :
    (∫ v, raw g h I X v ∂ρ.prod (privateLaw μ)) =
      ∑ K ∈ I.powerset, ∫ z, BridgeTerms.term μ h.left h.right h.a h.b h.c
        (BridgeTerms.correction (LocalMeans.cdf μ) g.predecessor g.a g.b g.c g.field)
        (BridgeTerms.mainPart (LocalMeans.cdf μ) g.a) K (I \ K) X z ∂ρ := by
  classical
  rw [moment_eq_responses]
  exact SplitExpansion.integral_responses_eq_sum_terms μ _ (LocalMeans.measurable_cdf μ)
    (LocalMeans.cdf_mem_unit μ) h.left h.right h.a h.b h.c g.predecessor g.a g.b g.c g.field I X

theorem moment_eq_sum_covering_terms [DecidableEq ι] [DecidableEq β]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    (I : Finset ι) (X : Finset β) :
    (∫ v, raw g h I X v ∂(sharedLaw μ).prod (privateLaw μ)) =
      ∑ K ∈ I.powerset with (∀ x ∈ X, h.left x ∈ K ∨ h.right x ∈ K),
        ∫ z, BridgeTerms.term μ h.left h.right h.a h.b h.c
          (BridgeTerms.correction (LocalMeans.cdf μ) g.predecessor g.a g.b g.c g.field)
          (BridgeTerms.mainPart (LocalMeans.cdf μ) g.a) K (I \ K) X z ∂sharedLaw μ := by
  classical
  rw [moment_eq_sum_terms]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro K hK hmiss
  simp only [Finset.mem_filter, hK, true_and] at hmiss
  push Not at hmiss
  obtain ⟨x, hx, hl, hr⟩ := hmiss
  exact (BridgeTerms.cdf_unmatched_term_cancels μ hsym _ (LocalMeans.measurable_cdf μ)
    (LocalMeans.cdf_mem_unit μ) h.left h.right hone h.a h.b h.c g.predecessor g.a g.b g.c
    g.field K (I \ K) X hx hl hr).2

end MostLikelyDelaunay.BlockLaw
