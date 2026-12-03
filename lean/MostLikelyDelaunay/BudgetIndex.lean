-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.BridgeBudget

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BudgetIndex

open BridgeBudget LocalMajorants Truncation

abbrev Slot (E R : Type*) := (E ⊕ E) ⊕ R
abbrev Choices (E R : Type*) := (E → Fin 3) × (R → Bool)
variable {E R ι : Type*} [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R]
  [Fintype ι] [DecidableEq ι]

def Hits (e : Slot E R ≃ ι) (K : Finset ι) : Prop :=
  ∀ x : E, e (.inl (.inl x)) ∈ K ∨ e (.inl (.inr x)) ∈ K

def encode (e : Slot E R ≃ ι) (K : Finset ι) : Choices E R :=
  (fun x => if e (.inl (.inl x)) ∈ K then
      (if e (.inl (.inr x)) ∈ K then 2 else 0) else 1,
    fun i => decide (e (.inr i) ∈ K))

noncomputable def decode (e : Slot E R ≃ ι) (p : Choices E R) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i =>
    match e.symm i with
    | .inl (.inl x) => p.1 x ≠ 1
    | .inl (.inr x) => p.1 x ≠ 0
    | .inr r => p.2 r = true)

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in

theorem decode_encode (e : Slot E R ≃ ι) (K : Finset ι) (hk : Hits e K) :
    decode e (encode e K) = K := by
  classical
  ext i
  obtain ⟨s, rfl⟩ := e.surjective i
  rcases s with (x | x) | r
  · have hx := hk x
    by_cases hl : e (.inl (.inl x)) ∈ K <;> by_cases hr : e (.inl (.inr x)) ∈ K <;>
      simp_all [decode, encode]
  · have hx := hk x
    by_cases hl : e (.inl (.inl x)) ∈ K <;> by_cases hr : e (.inl (.inr x)) ∈ K <;>
      simp_all [decode, encode]
  · simp [decode, encode]

omit [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R] in
theorem encode_injective_on_hits (e : Slot E R ≃ ι) :
    Set.InjOn (encode e) {K | Hits e K} := by
  intro K hK L hL h
  rw [← decode_encode e K hK, ← decode_encode e L hL, h]

def edgeMult (j : Fin 3) : ℝ := if j = 2 then 4 else 2

omit [DecidableEq E] [DecidableEq R] in

theorem multiplicity (e : Slot E R ≃ ι) (K : Finset ι) (hk : Hits e K) :
    (2 : ℝ)^K.card = (∏ x : E, edgeMult ((encode e K).1 x)) *
      ∏ i : R, if (encode e K).2 i then (2 : ℝ) else 1 := by
  classical
  let f := fun i : ι => if i ∈ K then (2 : ℝ) else 1
  have hbase : (2 : ℝ)^K.card = ∏ i : ι, f i := by simp [f]
  rw [hbase, ← e.prod_comp f, Fintype.prod_sum_type, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro x _
    have hx := hk x
    by_cases hl : e (.inl (.inl x)) ∈ K <;> by_cases hr : e (.inl (.inr x)) ∈ K <;>
      norm_num [f, encode, edgeMult, hl, hr] at *
  · apply Finset.prod_congr rfl
    intro i _
    simp [f, encode]

noncomputable def bareWeight (μ : Measure ℝ) (C G t s : ℝ) (e : Slot E R ≃ ι)
    (θ : R → ℝ) (K : Finset ι) : ℝ :=
  (∏ x : E, if e (.inl (.inl x)) ∈ K then
    (if e (.inl (.inr x)) ∈ K then bothMean μ C t s else leftMean μ C t s) else rightMean μ C t s) *
  ∏ i : R, if e (.inr i) ∈ K then soloMean μ C G t (θ i) else 1

private noncomputable def weighted (μ : Measure ℝ) (C G t s : ℝ)
    (θ : R → ℝ) (p : Choices E R) : ℝ :=
  (∏ x : E, endpointWeight μ C t s (p.1 x)) *
    ∏ i : R, if p.2 i then 2 * soloMean μ C G t (θ i) else 1

omit [DecidableEq E] [DecidableEq R] in
private theorem weight_encode (μ : Measure ℝ) (C G t s : ℝ) (e : Slot E R ≃ ι) (θ : R → ℝ)
    (K : Finset ι) (hk : Hits e K) :
    (2 : ℝ)^K.card * bareWeight μ C G t s e θ K = weighted μ C G t s θ (encode e K) := by
  classical
  rw [multiplicity e K hk]
  unfold bareWeight weighted
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro x _
    have hx := hk x
    by_cases hl : e (.inl (.inl x)) ∈ K <;> by_cases hr : e (.inl (.inr x)) ∈ K <;>
      norm_num [encode, edgeMult, endpointWeight, hl, hr] at *
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : e (.inr i) ∈ K <;> simp [encode, hi]

theorem fixed_bridges_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C G t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hG : 0 ≤ G) (hGC : G ≤ C)
    (hsmall : 4*C*mean μ t ≤ 1) (e : Slot E R ≃ ι) (θ : R → ℝ) (hθ : ∀ i, |θ i| ≤ mean μ t)
    (m : ℕ) (hm : Fintype.card R ≤ m) (family : Finset (Finset ι)) (hfamily : ∀ K ∈ family, Hits e K) :
    (∑ K ∈ family, (2 : ℝ)^K.card * bareWeight μ C G t s e θ K) ≤
      (128 * C^2 * joint μ t s)^Fintype.card E * Real.exp (12*C*m*mean μ t) := by
  classical
  have nonneg (p : Choices E R) : 0 ≤ weighted μ C G t s θ p := by
    have hC := hG.trans hGC
    have ha := mean_nonneg μ ht
    have hb := mean_nonneg μ hs
    have hw := joint_nonneg μ ht hs
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro x _
      unfold endpointWeight leftMean rightMean bothMean
      rw [one_exact μ ht hs, one_right_exact μ ht hs, two_exact μ ht hs]
      split_ifs <;> positivity
    · apply Finset.prod_nonneg
      intro i _
      unfold soloMean
      rw [cell_exact μ ht]
      split_ifs <;> positivity
  calc
    _ ≤ ∑ p : Choices E R, weighted μ C G t s θ p := by
      apply Finset.sum_le_sum_of_injOn (encode e)
      · exact (encode_injective_on_hits e).mono (fun K hK => hfamily K hK)
      · exact Finset.subset_univ _
      · intro K hK
        exact (weight_encode μ C G t s e θ K (hfamily K hK)).le
      · exact fun p _ _ => nonneg p
    _ = (∑ σ : E → Fin 3, ∏ x : E, endpointWeight μ C t s (σ x)) *
        ∑ τ : R → Bool, ∏ i : R, if τ i then 2 * soloMean μ C G t (θ i) else 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
      rfl
    _ ≤ _ := grouped_choices_bound μ E R ht hs hG hGC hsmall θ hθ m hm

end MostLikelyDelaunay.BudgetIndex
