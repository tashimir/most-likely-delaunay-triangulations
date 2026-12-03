-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticTail
import MostLikelyDelaunay.SharedCoordinates
import MostLikelyDelaunay.QuantileSigns

namespace MostLikelyDelaunay.EllipticTest
open MeasureTheory EllipticProjection EllipticRanges
open DecisionCell CandidateScales

noncomputable def normalized (M : ℂ ≃L[ℝ] ℂ) (u z : ℂ) : ℝ :=
  inner ℝ u z / scale M.toContinuousLinearMap u

theorem joint {ι : Type*} [Fintype ι] (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) (common : ∀ v : ℂ, ‖v‖=1 → ν.map (fun z=>inner ℝ v z)=μ)
    (M : ℂ ≃L[ℝ] ℂ) (u : ι → ℂ) (unit : ∀ i, ‖u i‖=1) :
    MeasurePreserving (fun (x : ι→ℂ) i=>normalized M (u i) (x i))
      (Measure.pi fun _ : ι=>ν.map M) (Measure.pi fun _ : ι=>μ) := by
  let : IsProbabilityMeasure (ν.map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).mpr inferInstance
  have meas (v : ℂ) : Measurable (normalized M v) :=
    (continuous_const.inner continuous_id).measurable.div_const _
  have single (i : ι) : (ν.map M).map (normalized M (u i))=μ := by
    let s := scale M.toContinuousLinearMap (u i)
    have pos : 0<s := (scale_bounds M (unit i)).1
    have proj := image_unit_law ν μ common M (unit i)
    have multi := congrArg (fun η : Measure ℝ=>η.map (fun x=>x/s)) proj
    have divMeas : Measurable (fun x : ℝ=>x/s) := by fun_prop
    rw [Measure.map_map divMeas (show Measurable (fun z : ℂ=>inner ℝ (u i) z) by fun_prop),
      Measure.map_map divMeas (show Measurable (fun x : ℝ=>scale M.toContinuousLinearMap (u i)*x) by fun_prop)] at multi
    have back : ((fun x : ℝ=>x/s) ∘ (fun x : ℝ=>s*x))=id := by funext x;simp [pos.ne']
    change (ν.map M).map (normalized M (u i)) = μ.map ((fun x : ℝ=>x/s) ∘ (fun x : ℝ=>s*x)) at multi
    simpa only [back,Measure.map_id] using multi
  refine ⟨Measurable.of_eval fun i=>(meas _).comp (measurable_pi_apply i),?_⟩
  rw [Measure.pi_map_pi (μ:=fun _ : ι=>ν.map M) (f:=fun i=>normalized M (u i)) (fun i=>(meas _).aemeasurable)]
  simp_rw [single]

theorem shared (M : ℂ ≃L[ℝ] ℂ) (u z : ℂ) :
    normalized M (-u) z = -normalized M u z := by simp [normalized,scale_neg];ring

theorem cell_sign (M : ℂ ≃L[ℝ] ℂ) (a b c d : ℂ) (au : ‖a‖=1) (bu : ‖b‖=1)
    (cu : ‖c‖=1) (du : ‖d‖=1) (w₁ w₂ w₃ θ : ℝ) (x y z v : ℂ) :
    let s := scale M.toContinuousLinearMap
    QuantileSigns.sign (w₁*inner ℝ a x-w₂*inner ℝ b y+w₃*inner ℝ c z-inner ℝ d v+θ) =
    QuantileSigns.sign (w₁*(s a/s d)*normalized M a x-w₂*(s b/s d)*normalized M b y+
      w₃*(s c/s d)*normalized M c z-normalized M d v+θ/s d) := by
  dsimp only
  have pos := (scale_bounds M du).1
  have identity : w₁*(scale M.toContinuousLinearMap a/scale M.toContinuousLinearMap d)*normalized M a x
      -w₂*(scale M.toContinuousLinearMap b/scale M.toContinuousLinearMap d)*normalized M b y
      +w₃*(scale M.toContinuousLinearMap c/scale M.toContinuousLinearMap d)*normalized M c z
      -normalized M d v+θ/scale M.toContinuousLinearMap d =
      (w₁*inner ℝ a x-w₂*inner ℝ b y+w₃*inner ℝ c z-inner ℝ d v+θ)/scale M.toContinuousLinearMap d := by
    unfold normalized
    field_simp [(scale_bounds M au).1.ne',(scale_bounds M bu).1.ne',(scale_bounds M cu).1.ne',pos.ne']
  rw [identity]
  simp [QuantileSigns.sign,div_neg_iff,pos,pos.not_gt,pos.ne']

end MostLikelyDelaunay.EllipticTest
