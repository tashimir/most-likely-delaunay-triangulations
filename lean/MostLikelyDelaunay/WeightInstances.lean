-- Supports "Uniform convergence of test densities" in the paper.
import MostLikelyDelaunay.BiasCalibration

open MeasureTheory ProbabilityTheory

namespace MostLikelyDelaunay.WeightInstances

open CellTests

noncomputable def affineLaw (μ : Measure ℝ) (a b c : ℝ) : Measure ℝ :=
  ((μ.prod (μ.prod μ)).prod μ).map (fun x : (ℝ × (ℝ × ℝ)) × ℝ =>
    x.2 - (a*x.1.1 + b*x.1.2.1 + c*x.1.2.2))

theorem zeroLaw_eq_affine {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : LinearCycle ι) (d : ι) (hne : g.predecessor d ≠ d) :
    BiasCalibration.zeroLaw μ g d = affineLaw μ (g.a d) (g.b d) (g.c d) := by
  let π := Measure.pi fun _ : ι => μ
  let pr := fun z : CycleNoise ι => ((z.1.1 d,(z.1.1 (g.predecessor d),z.1.2 d)),z.2 d)
  have hind := iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ (y : ℝ) => y) (fun _ => aemeasurable_id)
  have hu : MeasurePreserving (fun w : ι → ℝ => (w d,w (g.predecessor d))) π (μ.prod μ) := by
    refine ⟨(measurable_pi_apply d).prodMk (measurable_pi_apply _), ?_⟩
    have hm := (hind.indepFun (i := d) (j := g.predecessor d) hne.symm).map_prod_eq_prod_map_map
      (measurable_pi_apply d).aemeasurable (measurable_pi_apply _).aemeasurable
    simpa only [(measurePreserving_eval (fun _ : ι => μ) _).map_eq] using hm
  have heval := measurePreserving_eval (fun _ : ι => μ) d
  have hpr : MeasurePreserving pr (cycleNoiseLaw μ ι) ((μ.prod (μ.prod μ)).prod μ) :=
    (((measurePreserving_prodAssoc μ μ μ).comp (hu.prod heval)).prod heval)
  unfold BiasCalibration.zeroLaw affineLaw
  rw [← hpr.map_eq, Measure.map_map (by fun_prop) hpr.measurable]
  rfl

theorem residualLaw_eq_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] (a c : ℝ) :
    LocalDensityResponse.residualLaw μ a c = affineLaw μ a c 0 := by
  let pr := fun x : (ℝ × (ℝ × ℝ)) × ℝ => ((x.1.1,x.1.2.1),x.2)
  have hpr : MeasurePreserving pr ((μ.prod (μ.prod μ)).prod μ) ((μ.prod μ).prod μ) :=
    ((MeasurePreserving.id μ).prod (measurePreserving_fst (μ := μ) (ν := μ))).prod (MeasurePreserving.id μ)
  unfold LocalDensityResponse.residualLaw affineLaw
  rw [← hpr.map_eq, Measure.map_map (by fun_prop) hpr.measurable]
  congr 1
  funext x
  dsimp [pr]
  ring

end MostLikelyDelaunay.WeightInstances
