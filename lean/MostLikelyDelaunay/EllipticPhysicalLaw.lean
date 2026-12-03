-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticPhysical

namespace MostLikelyDelaunay.EllipticPhysicalLaw
open MeasureTheory ProbabilityTheory Mode OrthogonalVisibility Probability
open EllipticProjection EllipticTest EllipticPhysical EllipticLayout
open BlockLaw SiteProjection

noncomputable def proj (M : ℂ ≃L[ℝ] ℂ) (D : Bars n m) (t u : ℚ) (a : Slots D) :=
  normalized M (directionAt D t u a)

noncomputable def blocks (M : ℂ ≃L[ℝ] ℂ) {D : Bars n m} (H : GridCellContactModel.Contacts D)
    (t : ℚ) (field : ℝ) :=
  CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycleData M D t) (marked D H) (-field/markScale M t))

theorem linear_eq (M : ℂ ≃L[ℝ] ℂ) {D : Bars n m} {B I : Type*} [Fintype I]
    (H : GridCellContactModel.Contacts D) (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→I) (b : B) :
    linear H t u field lab b = Pattern.readout (blocks M H (t b) (field b)) (bridgeData M D H (u b)) ∘
      state (lab b) (proj M D (t b) (u b)) := by
  funext x q
  have eqn:=same_sign M H (t b) (u b) (field b) (x ∘ lab b) q
  change (if 0<physicalScore H (t b) (u b) (field b) (x ∘ lab b) q then true else false)=
    (if 0<normalizedScore M H (t b) (u b) (field b) (x ∘ lab b) q then true else false)
  simp only [eqn]

theorem projection (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) (μ : Measure ℝ)
    (common : ∀ u : ℂ,‖u‖=1→ν.map (fun z=>inner ℝ u z)=μ) {v : ℂ} (unit : ‖v‖=1) :
    MeasurePreserving (normalized M v) (ν.map M) μ := by
  let s:=scale M.toContinuousLinearMap v
  have pos : 0<s := (scale_bounds M unit).1
  have h := congrArg (fun θ : Measure ℝ=>θ.map (fun x=>x/s)) (image_unit_law ν μ common M unit)
  have meas : Measurable (fun x : ℝ=>x/s) := by fun_prop
  rw [Measure.map_map meas (show Measurable (fun z : ℂ=>inner ℝ v z) by fun_prop),
    Measure.map_map meas (show Measurable (fun x : ℝ=>s*x) by fun_prop)] at h
  have cancel : ((fun x : ℝ=>x/s) ∘ (fun x : ℝ=>s*x))=id := by funext x;simp [pos.ne']
  refine ⟨(continuous_const.inner continuous_id).measurable.div_const _,?_⟩
  change (ν.map M).map (normalized M v)=μ.map _ at h
  simpa only [cancel,Measure.map_id] using h

noncomputable instance ellipticProb (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map M) :=
  (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance

theorem independent {D : Bars n m} {B I : Type*} [Fintype B] [Fintype I]
    (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (common : ∀ u : ℂ,‖u‖=1→ν.map (fun z=>inner ℝ u z)=μ)
    (H : GridCellContactModel.Contacts D) (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→I)
    (distinct : Function.Injective (fun a : Σ _ : B,Slots D=>lab a.1 a.2)) :
    iIndepFun (linear H t u field lab) (Measure.pi (fun _ : I=>ν.map M)) := by
  have all := independent_readouts (ν.map M) μ lab distinct (fun b=>proj M D (t b) (u b))
    (fun b a=>projection M ν μ common (direction_unit D (t b) (u b) a))
    (fun b=>blocks M H (t b) (field b)) (fun b=>bridgeData M D H (u b))
  simpa only [←linear_eq] using all

theorem probability {D : Bars n m} {B I : Type*} [Fintype I]
    (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (common : ∀ u : ℂ,‖u‖=1→ν.map (fun z=>inner ℝ u z)=μ)
    (H : GridCellContactModel.Contacts D) (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→I)
    (b : B) (inj : Function.Injective (lab b)) (s : Cells D→Bool) :
    (Measure.pi (fun _ : I=>ν.map M)).real ((linear H t u field lab b) ⁻¹' {s}) =
      BlockModes.mass μ (NonconstantBlock.fieldCycles (cycleData M D (t b))
        (marked D H) (-(field b)/markScale M (t b))) (bridgeData M D H (u b)) s := by
  rw [linear_eq M]
  exact pattern_probability (ν.map M) μ _ inj _
    (fun a=>projection M ν μ common (direction_unit D (t b) (u b) a)) _ _ s

end MostLikelyDelaunay.EllipticPhysicalLaw
