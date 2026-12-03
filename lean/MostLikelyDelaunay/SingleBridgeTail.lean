-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.FixedBridges

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.SingleBridgeTail

open BlockLaw Selection FixedBridges BudgetIndex BridgeBudget LocalMajorants Truncation

variable {E R ι : Type*} [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R]
  [Fintype ι] [DecidableEq ι]

private noncomputable def edgeWeight (μ : Measure ℝ) (C t s : ℝ) (σ : E → Fin 3) : ℝ :=
  ∏ x, endpointWeight μ C t s (σ x)

private noncomputable def remainingWeight (μ : Measure ℝ) (C G t : ℝ) (θ : R → ℝ) (τ : R → Bool) : ℝ :=
  ∏ i, if τ i then 2 * soloMean μ C G t (θ i) else 1

omit [DecidableEq E] [DecidableEq R] in
private theorem weight_at (μ : Measure ℝ) (C G t s : ℝ) (e : Slot E R ≃ ι) (θ : R → ℝ)
    (K : Finset ι) (hk : Hits e K) :
    (2 : ℝ)^K.card * bareWeight μ C G t s e θ K =
      edgeWeight μ C t s ((encode e K).1) * remainingWeight μ C G t θ ((encode e K).2) := by
  classical
  rw [multiplicity e K hk]
  unfold bareWeight edgeWeight remainingWeight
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

theorem outside_budget (μ : Measure ℝ) [IsProbabilityMeasure μ] {C G t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hG : 0 ≤ G) (hGC : G ≤ C) (hsmall : 4*C*mean μ t ≤ 1)
    (e : Slot E R ≃ ι) (hE : Fintype.card E = 1) (θ : R → ℝ) (hθ : ∀ i, |θ i| ≤ mean μ t)
    (m : ℕ) (hm : Fintype.card R ≤ m) (family : Finset (Finset ι))
    (hhit : ∀ K ∈ family, Hits e K) (hout : ∀ K ∈ family, ∃ i : R, e (.inr i) ∈ K) :
    (∑ K ∈ family, (2:ℝ)^K.card * bareWeight μ C G t s e θ K) ≤
      (128*C^2*joint μ t s) * (Real.exp (12*C*m*mean μ t) - 1) := by
  classical
  let A := edgeWeight (E := E) μ C t s
  let B := remainingWeight μ C G t θ
  let zero : R → Bool := fun _ => false
  let tail := (Finset.univ : Finset (R → Bool)).erase zero
  have hC := hG.trans hGC
  have ha := mean_nonneg μ ht
  have hb := mean_nonneg μ hs
  have hw := joint_nonneg μ ht hs
  have hA (σ : E → Fin 3) : 0 ≤ A σ := by
    apply Finset.prod_nonneg
    intro x _
    unfold endpointWeight leftMean rightMean bothMean
    rw [one_exact μ ht hs, one_right_exact μ ht hs, two_exact μ ht hs]
    split_ifs <;> positivity
  have hB (τ : R → Bool) : 0 ≤ B τ := by
    apply Finset.prod_nonneg
    intro i _
    unfold soloMean
    rw [cell_exact μ ht]
    split_ifs <;> positivity
  have hB0 : B zero = 1 := by simp [B, zero, remainingWeight]
  have soloBound : (∑ τ, B τ) ≤ Real.exp (12*C*m*mean μ t) := by
    have hb0 := grouped_choices_bound μ Empty R ht hs hG hGC hsmall θ hθ m hm
    simpa [B, remainingWeight] using hb0
  have edgeBound : (∑ σ, A σ) ≤ 128*C^2*joint μ t s := by
    have edgeSum : (∑ j : Fin 3, endpointWeight μ C t s j) = edgeAllowance μ C t s := by
      rw [Fin.sum_univ_three]
      norm_num [endpointWeight, edgeAllowance, add_assoc]
    change (∑ σ : E → Fin 3, ∏ i, endpointWeight μ C t s (σ i)) ≤ _
    rw [← Fintype.prod_sum (fun (_ : E) (j : Fin 3) => endpointWeight μ C t s j)]
    simp only [edgeSum, Finset.prod_const, Finset.card_univ, hE, pow_one]
    exact edge_allowance_bound μ hC ht hs hsmall
  have hTail : (∑ τ ∈ tail, B τ) ≤ Real.exp (12*C*m*mean μ t) - 1 := by
    have hh := Finset.sum_erase_add (Finset.univ : Finset (R → Bool)) B (Finset.mem_univ zero)
    rw [hB0] at hh
    dsimp [tail]
    linarith
  calc
    _ ≤ ∑ p ∈ (Finset.univ : Finset (E → Fin 3)) ×ˢ tail, A p.1 * B p.2 := by
      apply Finset.sum_le_sum_of_injOn (encode e)
      · exact (encode_injective_on_hits e).mono (fun K hK => hhit K hK)
      · intro p hp
        obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨i,hi⟩ := hout K hK
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
        intro eq
        have hh := congrFun eq i
        simp [encode, zero, hi] at hh
      · exact fun K hK => (weight_at μ C G t s e θ K (hhit K hK)).le
      · exact fun p _ _ => mul_nonneg (hA p.1) (hB p.2)
    _ = (∑ σ, A σ) * ∑ τ ∈ tail, B τ := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := mul_le_mul edgeBound hTail (Finset.sum_nonneg fun i _ => hB i) (by positivity)

variable {β : Type*} [DecidableEq β]

noncomputable def outsideMass (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (x : β) : ℝ := by
  classical
  exact ∑ K ∈ Finset.univ.powerset with (∃ i ∈ K, i ≠ h.left x ∧ i ≠ h.right x),
    ∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H {x}|

noncomputable def nonleadingMass (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (x : β) : ℝ :=
  outsideMass μ g h x + ∑ H ∈ (Finset.univ \ {h.left x, h.right x}).powerset,
    |termMean μ g h {h.left x, h.right x} H {x}|

theorem nonleading_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) {C₀ C G t s : ℝ}
    (P : Parameters μ g h C₀ C G t s) (x : β) (m : ℕ) (hm : Fintype.card ι ≤ m) :
    nonleadingMass μ g h x ≤ (128*C^2*joint μ t s) * (Real.exp (12*C*m*mean μ t) - 1)
      + 256*C^3*joint μ t s*mean μ t := by
  classical
  let X : Finset β := {x}
  let l := fun v : X => h.left v
  let r := fun v : X => h.right v
  let R := Grouping.remaining l r
  let e : Slot (↥X) (↥R) ≃ ι := Equiv.ofBijective
    (SharedCoordinates.slot l r (fun i : R => i.val))
    (Grouping.slot_bijective l r (fun i => P.distinct_ends i.val)
      (fun i v w hv hw => Subtype.ext (P.incidence i v.val w.val hv hw)))
  let w := bareWeight μ C G t s e (fun i : R => g.field i.val)
  have cover (K : Finset ι) : Hits e K ↔ ∀ v ∈ X, h.left v ∈ K ∨ h.right v ∈ K :=
    ⟨fun hh v hv => hh ⟨v,hv⟩, fun hh v => hh v.val v.property⟩
  have bound (K : Finset ι) (hh : Hits e K) (H : Finset ι) : |termMean μ g h K H X| ≤ w K :=
    TermFactor.abs_termMean_le_product μ P.symmetry g h P.pred_injective P.distinct_ends P.incidence
      P.lipschitz P.nonneg_G P.nonneg_t P.nonneg_s P.one_le_C P.coeff_scale K H X
      (fun i _ => P.coeff_cell i) (fun v _ => P.coeff_bridge v) (fun v _ => P.zero_ends v) ((cover K).1 hh)
  have hRm : Fintype.card (↥R) ≤ m :=
    (Fintype.card_le_of_injective (fun i : R => i.val) Subtype.val_injective).trans hm
  let outside := Finset.univ.powerset.filter (fun K : Finset ι => ∃ i ∈ K, i ≠ h.left x ∧ i ≠ h.right x)
  let family := outside.filter (fun K => Hits e K)
  have hout (K) (hK : K ∈ family) : ∃ i : R, e (.inr i) ∈ K := by
    obtain ⟨i,hi,hl,hr⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2
    have hR : i ∈ R := by
      simp only [R, Grouping.remaining, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      have hv : (v : β) = x := Finset.mem_singleton.mp v.property
      simpa [l,r,hv] using And.intro (Ne.symm hl) (Ne.symm hr)
    exact ⟨⟨i,hR⟩,hi⟩
  have hfirst : outsideMass μ g h x ≤ (128*C^2*joint μ t s) * (Real.exp (12*C*m*mean μ t)-1) := by
    calc
      _ = ∑ K ∈ family, ∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H X| := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro K hK hmiss
        apply uncovered_zero μ P.symmetry g h P.incidence K X
        exact fun hh => hmiss (Finset.mem_filter.mpr ⟨hK,(cover K).2 hh⟩)
      _ ≤ ∑ K ∈ family, (2:ℝ)^K.card * w K := Finset.sum_le_sum (fun K hK =>
        sum_main_le μ P.symmetry g h K X (bound K (Finset.mem_filter.mp hK).2))
      _ ≤ _ := outside_budget μ P.nonneg_t P.nonneg_s P.nonneg_G P.le_C P.small e
        (by simp [X]) (fun i : R => g.field i.val) (fun i => P.field i.val) m hRm family
        (fun _ hK => (Finset.mem_filter.mp hK).2) hout
  let K : Finset ι := {h.left x, h.right x}
  have hit : Hits e K := by
    intro v
    have hv : (v : β) = x := Finset.mem_singleton.mp v.property
    left
    change h.left v.val ∈ K
    simp [K, hv]
  have eqW : w K = bothMean μ C t s := by
    unfold w bareWeight
    have endpoints (v : X) : e (.inl (.inl v)) ∈ K ∧ e (.inl (.inr v)) ∈ K := by
      have hv : (v : β) = x := Finset.mem_singleton.mp v.property
      change h.left v.val ∈ K ∧ h.right v.val ∈ K
      simp [K,hv]
    have others (i : R) : e (.inr i) ∉ K := by
      have hi : ∀ v : X, l v ≠ i.val ∧ r v ≠ i.val := by
        simpa only [R, Grouping.remaining, Finset.mem_filter, Finset.mem_univ, true_and] using i.property
      have hh := hi ⟨x,Finset.mem_singleton_self _⟩
      change i.val ∉ K
      simpa [K,l,r,ne_comm] using hh
    simp only [(endpoints _).1, (endpoints _).2, ite_true, others, ite_false, Finset.prod_const_one,
      mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_coe, X, Finset.card_singleton, pow_one]
  have hmain := sum_main_le μ P.symmetry g h K X (bound K hit)
  rw [eqW, show K.card = 2 by simp [K, P.distinct_ends x], show (2:ℝ)^2 = 4 by norm_num] at hmain
  have ht := two_bound μ P.nonneg_t P.nonneg_s (P.nonneg_G.trans P.le_C)
  change bothMean μ C t s ≤ _ at ht
  apply add_le_add hfirst
  exact hmain.trans (by linarith only [ht])

end MostLikelyDelaunay.SingleBridgeTail
