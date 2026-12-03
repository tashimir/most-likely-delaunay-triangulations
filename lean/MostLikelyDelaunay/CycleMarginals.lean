-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.BlockEstimate
import MostLikelyDelaunay.FieldLaw

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.CycleMarginals

open BlockLaw CellTests FieldLaw

variable {V β : Type*} {C : V → Type*}

def flatten (g : (v : V) → LinearCycle (C v)) : LinearCycle (Sigma C) where
  predecessor := fun i => ⟨i.1,(g i.1).predecessor i.2⟩
  a := fun i => (g i.1).a i.2
  b := fun i => (g i.1).b i.2
  c := fun i => (g i.1).c i.2
  field := fun i => (g i.1).field i.2

private abbrev Triple := (ℝ × ℝ) × ℝ
private noncomputable def tripleLaw (μ : Measure ℝ) := (μ.prod μ).prod μ

private def pack {I : Type*} (x : I → Triple) : CycleNoise I :=
  ((fun i => (x i).1.1,fun i => (x i).1.2),fun i => (x i).2)

private theorem pack_preserves {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (pack (I := I)) (Measure.pi fun _ => tripleLaw μ) (cycleNoiseLaw μ I) :=
  ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => μ) (fun _ => μ)).prod
    (MeasurePreserving.id _)).comp
    (measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) ℝ I (fun _ => μ.prod μ) (fun _ => μ))

private def flatNoise (x : (v : V) → C v → Triple) (i : Sigma C) := x i.1 i.2

variable [Fintype V] [∀ v, Fintype (C v)]

private theorem flatten_preserves (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (flatNoise (C := C)) (Measure.pi fun v => Measure.pi fun _ : C v => tripleLaw μ)
      (Measure.pi fun _ : Sigma C => tripleLaw μ) := by
  classical
  let τ := tripleLaw μ
  let _ : IsProbabilityMeasure τ := by dsimp [τ,tripleLaw]; infer_instance
  have hm : Measurable (flatNoise (C := C)) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have ep : flatNoise (C := C) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun v => Set.univ.pi (fun q => s ⟨v,q⟩)) := by
    ext x
    change (flatNoise x ∈ Set.univ.pi s) ↔ _
    simp only [Set.mem_univ_pi]
    exact ⟨fun h v q => h ⟨v,q⟩,fun h i => h i.1 i.2⟩
  rw [ep]
  change (Measure.pi fun v => Measure.pi (fun _ : C v => τ))
    (Set.univ.pi (fun v => Set.univ.pi (fun q => s ⟨v,q⟩))) = ∏ i, τ (s i)
  simp only [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun i : Sigma C => τ (s i))).symm

variable [Fintype β]

theorem marginal_eq_product (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : (v : V) → LinearCycle (C v))
    (h : Bridges (Sigma C) β) (s : (Sigma C ⊕ β) → Bool) :
    Marginal.cycleProbability μ (flatten g) h s =
      ∏ v, (cycleNoiseLaw μ (C v)).real ((g v).positive ⁻¹' {fun q => s (.inl ⟨v,q⟩)}) := by
  classical
  let t := fun i : Sigma C => s (.inl i)
  let D := (flatten g).positive ⁻¹' {t}
  have hD : MeasurableSet D :=
    (measurable_pi_iff.mpr (flatten g).measurable_positive) (measurableSet_singleton _)
  let proj := fun w : Shared (Sigma C) × Private (Sigma C) β => (w.1,w.2.1)
  have pp : MeasurePreserving proj ((sharedLaw μ).prod (privateLaw μ)) (cycleNoiseLaw μ (Sigma C)) :=
    (MeasurePreserving.id (sharedLaw μ)).prod
      (measurePreserving_fst (μ := Measure.pi fun _ : Sigma C => μ) (ν := Measure.pi fun _ : β => μ.prod μ))
  have hpred (w : Shared (Sigma C) × Private (Sigma C) β) :
      (fun i => Pattern.readout (flatten g) h w (.inl i)) = (flatten g).positive (proj w) := by
    funext i
    change (if 0 < level _ w.1 i - w.2.1 i then true else false) = _
    rw [level_sub_private]
    rfl
  have hmarg : Marginal.cycleProbability μ (flatten g) h s = (cycleNoiseLaw μ (Sigma C)).real D := by
    unfold Marginal.cycleProbability
    have he : (fun (w : Shared (Sigma C) × Private (Sigma C) β) i => Pattern.readout (flatten g) h w (.inl i)) ⁻¹' {t} = proj ⁻¹' D := by
      ext w
      exact (iff_of_eq (congrArg (· = t) (hpred w)))
    change ((sharedLaw μ).prod (privateLaw μ)).real ((fun w i => Pattern.readout (flatten g) h w (.inl i)) ⁻¹' {t}) = _
    rw [he]
    rw [← map_measureReal_apply pp.measurable hD, pp.map_eq]
  let τ := tripleLaw μ
  let _ : IsProbabilityMeasure τ := by dsimp [τ,tripleLaw]; infer_instance
  let ν := fun v => Measure.pi fun _ : C v => τ
  let group := fun x : (v : V) → C v → Triple => pack (flatNoise x)
  have hp : MeasurePreserving group (Measure.pi ν) (cycleNoiseLaw μ (Sigma C)) :=
    (pack_preserves μ).comp (flatten_preserves μ)
  let A (v : V) := (g v).positive ⁻¹' {fun q => t ⟨v,q⟩}
  have hA (v : V) : MeasurableSet (A v) :=
    (measurable_pi_iff.mpr (g v).measurable_positive) (measurableSet_singleton _)
  have er : group ⁻¹' D = Set.univ.pi (fun v => pack ⁻¹' A v) := by
    ext x
    change ((flatten g).positive (group x) = t) ↔ _
    rw [Set.mem_univ_pi]
    exact ⟨fun h v => funext fun q => congrFun h ⟨v,q⟩,
      fun h => funext fun i => congrFun (h i.1) i.2⟩
  rw [hmarg, ← hp.map_eq, map_measureReal_apply hp.measurable hD, er]
  change ((Measure.pi ν) (Set.univ.pi (fun v => pack ⁻¹' A v))).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro v _
  change (ν v).real (pack ⁻¹' A v) = (cycleNoiseLaw μ (C v)).real (A v)
  rw [← map_measureReal_apply (pack_preserves μ).measurable (hA v), (pack_preserves μ).map_eq]

theorem normalized_marginal_eq_product (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : (v : V) → LinearCycle (C v)) (h : Bridges (Sigma C) β) (s : Sigma C ⊕ β → Bool) :
    (2:ℝ)^Fintype.card (Sigma C) * Marginal.cycleProbability μ (flatten g) h s =
      ∏ v, normalized μ (g v) (fun q => s (.inl ⟨v,q⟩)) := by
  rw [marginal_eq_product]
  simp only [normalized, Fintype.card_sigma, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem block_probability_bound [DecidableEq (Sigma C)] [DecidableEq β]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (g : (v : V) → LinearCycle (C v))
    (h : Bridges (Sigma C) β) (s : Sigma C ⊕ β → Bool)
    {C₀ D G t a : ℝ} (P : FixedBridges.Parameters μ (flatten g) h C₀ D G t a) (m : ℕ)
    (hm : Fintype.card (Sigma C) ≤ m) (hn : Fintype.card β ≤ m)
    (hat : a ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1) :
    |(2:ℝ)^Fintype.card (Sigma C ⊕ β) * ((sharedLaw μ).prod (privateLaw μ)).real
      (Pattern.readout (flatten g) h ⁻¹' {s}) -
      ((∏ v, normalized μ (g v) (fun q => s (.inl ⟨v,q⟩))) +
        ∑ x, (BlockEstimate.pair μ (flatten g) h s (h.left x) x +
               BlockEstimate.pair μ (flatten g) h s (h.right x) x))| ≤
      BridgeRemainder.constant D * (m:ℝ)^2 * Truncation.mean μ t * Truncation.joint μ t a := by
  rw [← normalized_marginal_eq_product μ g h s]
  exact BlockEstimate.linear_probability_bound μ (flatten g) h s P m hm hn hat hsize

end MostLikelyDelaunay.CycleMarginals
