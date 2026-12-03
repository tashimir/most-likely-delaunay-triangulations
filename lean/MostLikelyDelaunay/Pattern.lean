-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.BlockLaw

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Pattern

open BlockLaw

variable {ι β : Type*} [Fintype ι] [Fintype β]

noncomputable def value (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (v : Shared ι × Private ι β) : ι ⊕ β → ℝ :=
  Sum.elim (fun i => level g v.1 i - v.2.1 i) (fun x => bridgeValue h x v.1 (v.2.2 x))

noncomputable def readout (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (v : Shared ι × Private ι β) (j : ι ⊕ β) : Bool :=
  if 0 < value g h v j then true else false

def signOf (s : Bool) : ℝ := if s then 1 else -1

omit [Fintype ι] [Fintype β] in
theorem measurable_value (g : CellTests.LinearCycle ι) (h : Bridges ι β) (j : ι ⊕ β) :
    Measurable (fun v => value g h v j) := by
  cases j <;> dsimp [value, level, bridgeValue] <;> fun_prop

omit [Fintype ι] [Fintype β] in
theorem measurable_readout (g : CellTests.LinearCycle ι) (h : Bridges ι β) :
    Measurable (readout g h) := by
  apply measurable_pi_iff.mpr
  intro j
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_value g h j))
    measurable_const measurable_const

theorem ae_all_ne_zero (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) :
    ∀ᵐ v ∂ρ.prod (privateLaw μ), ∀ j, value g h v j ≠ 0 := by
  apply ae_all_iff.mpr
  intro j
  unfold privateLaw
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_value g h j) measurable_const).compl).2
  filter_upwards with z
  cases j with
  | inl i =>
    have hq : ∀ᵐ q ∂Measure.pi (fun _ : ι => μ), q i ≠ level g z i :=
      (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae (μ.ae_ne _)
    have ht : ∀ᵐ q ∂Measure.pi (fun _ : ι => μ), level g z i - q i ≠ 0 :=
      hq.mono fun _ hne => sub_ne_zero.mpr hne.symm
    exact Measure.quasiMeasurePreserving_fst.ae ht
  | inr x =>
    have hb : ∀ᵐ r ∂Measure.pi (fun _ : β => μ.prod μ), bridgeValue h x z (r x) ≠ 0 :=
      (measurePreserving_eval (fun _ : β => μ.prod μ) x).quasiMeasurePreserving.ae
        (Bridge.bridge_test_ae_ne_zero μ (h.a x) (h.b x) (h.c x) (z.2 (h.left x), z.2 (h.right x)))
    exact Measure.quasiMeasurePreserving_snd.ae hb

private theorem signPair_value (s : Bool) (w : ℝ) (hw : w ≠ 0) :
    Cycles.signPair s (if 0 < w then true else false) = signOf s * Bridge.testSign w := by
  rcases lt_or_gt_of_ne hw with hw | hw <;> cases s <;>
    simp [Cycles.signPair, signOf, Bridge.testSign, hw, not_lt.mpr hw.le]

theorem character_integral_eq_raw (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool) (A : Finset (ι ⊕ β)) :
    (∫ v, ∏ j ∈ A, Cycles.signPair (s j) (readout g h v j) ∂ρ.prod (privateLaw μ)) =
      (∏ j ∈ A, signOf (s j)) * ∫ v, raw g h A.toLeft A.toRight v ∂ρ.prod (privateLaw μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_ne_zero ρ μ g h] with v hv
  calc
    _ = ∏ j ∈ A, signOf (s j) * Bridge.testSign (value g h v j) :=
      Finset.prod_congr rfl (fun j _ => signPair_value (s j) _ (hv j))
    _ = _ := by
      rw [Finset.prod_mul_distrib,
        Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight A (fun j => Bridge.testSign (value g h v j))]
      rfl

theorem normalized_probability_eq_raw (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool) :
    (2 : ℝ) ^ Fintype.card (ι ⊕ β) * (ρ.prod (privateLaw μ)).real (readout g h ⁻¹' {s}) =
      ∑ A ∈ (Finset.univ : Finset (ι ⊕ β)).powerset, (∏ j ∈ A, signOf (s j)) *
        ∫ v, raw g h A.toLeft A.toRight v ∂ρ.prod (privateLaw μ) := by
  let _ : IsProbabilityMeasure (privateLaw (ι := ι) (β := β) μ) := by unfold privateLaw; infer_instance
  rw [← Signs.prob_from_signedMoments _ _ (measurable_readout g h) s]
  exact Finset.sum_congr rfl (fun A _ => character_integral_eq_raw ρ μ g h s A)

theorem normalized_probability_eq_sum_terms [DecidableEq ι] (ρ : Measure (Shared ι)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι ⊕ β → Bool) :
    (2 : ℝ) ^ Fintype.card (ι ⊕ β) * (ρ.prod (privateLaw μ)).real (readout g h ⁻¹' {s}) =
      ∑ A ∈ (Finset.univ : Finset (ι ⊕ β)).powerset, (∏ j ∈ A, signOf (s j)) *
        ∑ K ∈ A.toLeft.powerset, ∫ z, BridgeTerms.term μ h.left h.right h.a h.b h.c
          (BridgeTerms.correction (LocalMeans.cdf μ) g.predecessor g.a g.b g.c g.field)
          (BridgeTerms.mainPart (LocalMeans.cdf μ) g.a) K (A.toLeft \ K) A.toRight z ∂ρ := by
  rw [normalized_probability_eq_raw]
  simp_rw [moment_eq_sum_terms]

theorem normalized_probability_eq_covering_terms [DecidableEq ι] [DecidableEq β]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    (s : ι ⊕ β → Bool) :
    (2 : ℝ) ^ Fintype.card (ι ⊕ β) * ((sharedLaw μ).prod (privateLaw μ)).real (readout g h ⁻¹' {s}) =
      ∑ A ∈ (Finset.univ : Finset (ι ⊕ β)).powerset, (∏ j ∈ A, signOf (s j)) *
        ∑ K ∈ A.toLeft.powerset with (∀ x ∈ A.toRight, h.left x ∈ K ∨ h.right x ∈ K),
          ∫ z, BridgeTerms.term μ h.left h.right h.a h.b h.c
            (BridgeTerms.correction (LocalMeans.cdf μ) g.predecessor g.a g.b g.c g.field)
            (BridgeTerms.mainPart (LocalMeans.cdf μ) g.a) K (A.toLeft \ K) A.toRight z ∂sharedLaw μ := by
  let _ : IsProbabilityMeasure (sharedLaw (ι := ι) μ) := by unfold sharedLaw; infer_instance
  rw [normalized_probability_eq_raw]
  simp_rw [moment_eq_sum_covering_terms μ hsym g h hone]

end MostLikelyDelaunay.Pattern
