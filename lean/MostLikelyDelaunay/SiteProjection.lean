-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.SharedCoordinates
import MostLikelyDelaunay.Pattern
import MostLikelyDelaunay.ProjectionTail
import MostLikelyDelaunay.IncirclePolynomial

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MostLikelyDelaunay.SiteProjection

open BlockLaw

abbrev Slot (I E : Type*) := (I ⊕ I) ⊕ (I ⊕ (E ⊕ E))

def pack {I E : Type*} (a : Slot I E → ℝ) : Shared I × Private I E :=
  ((fun i => a (.inl (.inl i)), fun i => a (.inl (.inr i))),
   (fun i => a (.inr (.inl i)), fun e => (a (.inr (.inr (.inl e))), a (.inr (.inr (.inr e))))))

theorem pack_law {I E : Type*} [Fintype I] [Fintype E] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (pack (I := I) (E := E)) (Measure.pi fun _ : Slot I E => μ)
      ((sharedLaw μ).prod (privateLaw μ)) := by
  have top := measurePreserving_sumPiEquivProdPi (fun _ : Slot I E => μ)
  have shared := measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ I => μ)
  have priv := measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ (E ⊕ E) => μ)
  have bridge := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ E (fun _ => μ) (fun _ => μ)).symm.comp
    (measurePreserving_sumPiEquivProdPi (fun _ : E ⊕ E => μ))
  exact (shared.prod (((MeasurePreserving.id (Measure.pi fun _ : I => μ)).prod bridge).comp priv)).comp top

theorem rotated {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) (n : X) (R : X ≃ₗᵢ[ℝ] X) (law : MeasurePreserving R ν ν) :
    MeasurePreserving (fun z => inner ℝ (R n) z) ν (ν.map fun z => inner ℝ n z) :=
  ⟨(continuous_const.inner continuous_id).measurable,ProjectionTail.transported_projection ν R law n⟩

section Sites

variable {X J I E : Type*} [MeasurableSpace X] [Fintype J] [Fintype I] [Fintype E]

def state (label : Slot I E → J) (proj : Slot I E → X → ℝ) (x : J → X) :
    Shared I × Private I E := pack fun i => proj i (x (label i))

private theorem select_slots {U : Type*} [Fintype U] (ν : Measure X) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (label : U → J) (inj : Function.Injective label)
    (proj : U → X → ℝ) (law : ∀ q, MeasurePreserving (proj q) ν μ) :
    MeasurePreserving (fun (x : J → X) q => proj q (x (label q))) (Measure.pi fun _ : J => ν)
      (Measure.pi fun _ : U => μ) :=
  (measurePreserving_pi (fun _ => ν) (fun _ => μ) law).comp (SharedCoordinates.reindex_iid ν label inj)

theorem state_law (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (label : Slot I E → J) (inj : Function.Injective label)
    (proj : Slot I E → X → ℝ) (law : ∀ q, MeasurePreserving (proj q) ν μ) :
    MeasurePreserving (state label proj) (Measure.pi fun _ : J => ν) ((sharedLaw μ).prod (privateLaw μ)) :=
  (pack_law μ).comp (select_slots ν μ label inj proj law)

theorem pattern_probability (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (label : Slot I E → J) (inj : Function.Injective label)
    (proj : Slot I E → X → ℝ) (law : ∀ q, MeasurePreserving (proj q) ν μ)
    (g : CellTests.LinearCycle I) (h : Bridges I E) (s : I ⊕ E → Bool) :
    (Measure.pi fun _ : J => ν).real ((Pattern.readout g h ∘ state label proj) ⁻¹' {s}) =
    ((sharedLaw μ).prod (privateLaw μ)).real (Pattern.readout g h ⁻¹' {s}) :=
  (state_law ν μ label inj proj law).measureReal_preimage
    ((Pattern.measurable_readout g h) (measurableSet_singleton s)).nullMeasurableSet

end Sites

private theorem regroup {B : Type*} [Fintype B] {U : B → Type*} [∀ b,Fintype (U b)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (a : Sigma U → ℝ) b j => a ⟨b,j⟩)
      (Measure.pi fun _ : Sigma U => μ) (Measure.pi fun b => Measure.pi fun _ : U b => μ) := by
  let e := MeasurableEquiv.piCurry (fun (b : B) (_ : U b) => ℝ)
  have ungroup : MeasurePreserving e.symm (Measure.pi fun b => Measure.pi fun _ : U b => μ)
      (Measure.pi fun _ : Sigma U => μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have pre : e.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun b => Set.univ.pi (fun j => s ⟨b,j⟩)) := by
      ext y
      change (∀ i ∈ Set.univ, y i.1 i.2 ∈ s i) ↔ ∀ b ∈ Set.univ, ∀ j ∈ Set.univ, y b j ∈ s ⟨b,j⟩
      simp only [Set.mem_univ, forall_const, Sigma.forall]
    rw [pre,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun q : Sigma U => μ (s q))).symm
  exact ungroup.symm

section Collection

variable {X J B : Type*} [MeasurableSpace X] [Fintype J] [Fintype B]
    {I E : B → Type*} [∀ b,Fintype (I b)] [∀ b,Fintype (E b)]

theorem collection_law (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (label : (b : B) → Slot (I b) (E b) → J)
    (inj : Function.Injective (fun q : Σ b, Slot (I b) (E b) => label q.1 q.2))
    (proj : (b : B) → Slot (I b) (E b) → X → ℝ) (law : ∀ b q, MeasurePreserving (proj b q) ν μ) :
    MeasurePreserving (fun x b => state (label b) (proj b) x) (Measure.pi fun _ : J => ν)
      (Measure.pi fun b => (sharedLaw (ι := I b) μ).prod (privateLaw (ι := I b) (β := E b) μ)) := by
  let U := fun b => Slot (I b) (E b)
  have slots := select_slots ν μ (fun q : Sigma U => label q.1 q.2) inj
    (fun q => proj q.1 q.2) (fun q => law q.1 q.2)
  have split := (regroup (U := U) μ).comp slots
  exact (measurePreserving_pi _ _ (fun b => pack_law (I := I b) (E := E b) μ)).comp split

theorem independent_readouts (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (label : (b : B) → Slot (I b) (E b) → J)
    (inj : Function.Injective (fun q : Σ b, Slot (I b) (E b) => label q.1 q.2))
    (proj : (b : B) → Slot (I b) (E b) → X → ℝ) (law : ∀ b q, MeasurePreserving (proj b q) ν μ)
    (g : (b : B) → CellTests.LinearCycle (I b)) (h : (b : B) → Bridges (I b) (E b)) :
    iIndepFun (fun b => Pattern.readout (g b) (h b) ∘ state (label b) (proj b)) (Measure.pi fun _ : J => ν) := by
  let L := fun b => (sharedLaw (ι := I b) μ).prod (privateLaw (ι := I b) (β := E b) μ)
  have joint := collection_law ν μ label inj proj law
  have one b : MeasurePreserving (state (label b) (proj b)) (Measure.pi fun _ : J => ν) (L b) :=
    (measurePreserving_eval L b).comp joint
  have hi : iIndepFun (fun b => state (label b) (proj b)) (Measure.pi fun _ : J => ν) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun b => (one b).measurable.aemeasurable)).2
    simpa only [funext (fun b => (one b).map_eq)] using joint.map_eq
  exact hi.comp (fun b => Pattern.readout (g b) (h b)) (fun b => Pattern.measurable_readout (g b) (h b))

end Collection

open IncirclePolynomial

noncomputable def frame (n z : Point) : Point := (dot n z, -n.2*z.1+n.1*z.2)

theorem frame_norm (n z : Point) (hn : normSq n = 1) : normSq (frame n z) = normSq z := by
  calc
    _ = normSq n * normSq z := by unfold normSq frame dot; ring
    _ = _ := by rw [hn,one_mul]

theorem cartesian_collection {J B : Type*} [Fintype J] [Fintype B]
    {I E : B → Type*} [∀ b,Fintype (I b)] [∀ b,Fintype (E b)]
    (ν : Measure Point) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving Prod.fst ν μ) (invariant : ∀ n, normSq n = 1 → MeasurePreserving (frame n) ν ν)
    (label : (b : B) → Slot (I b) (E b) → J)
    (inj : Function.Injective (fun q : Σ b, Slot (I b) (E b) => label q.1 q.2))
    (direction : (b : B) → Slot (I b) (E b) → Point) (unit : ∀ b q, normSq (direction b q) = 1) :
    MeasurePreserving (fun x b => state (label b) (fun q => dot (direction b q)) x)
      (Measure.pi fun _ : J => ν)
      (Measure.pi fun b => (sharedLaw (ι := I b) μ).prod (privateLaw (ι := I b) (β := E b) μ)) :=
  collection_law ν μ label inj _ (fun b q => hμ.comp (invariant (direction b q) (unit b q)))

end MostLikelyDelaunay.SiteProjection
