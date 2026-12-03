-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianPlanarEdge
import MostLikelyDelaunay.GenericInput

open MeasureTheory ProbabilityTheory
namespace MostLikelyDelaunay.GaussianFourCoordinates
open GaussianEdge GaussianPlanarEdge GaussianFourEvent GaussianShift
open IncirclePolynomial StabilityFaces StabilityGeneric
noncomputable section

def samples (x : Fin 8→ℝ) := ((raw x 0,raw x 1),(raw x 2,raw x 3))

private def firstTwo (n : ℕ) :=
  (MeasurableEquiv.prodAssoc : (ℝ×ℝ)×(Fin n→ℝ) ≃ᵐ ℝ×ℝ×(Fin n→ℝ)).symm ∘
  Prod.map id (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ∘
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0

private theorem firstTwo_preserves (n : ℕ) : MeasurePreserving (firstTwo n) (base (n+2)) (pair.prod (base n)) := by
  exact (measurePreserving_prodAssoc normal normal (base n)).symm.comp
    (((MeasurePreserving.id normal).prod (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => normal) 0)).comp
     (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => normal) 0))

theorem samples_preserves : MeasurePreserving samples (base 8) four := by
  have two := measurePreserving_piFinTwo (fun _ : Fin 2 => normal)
  have m4 := ((MeasurePreserving.id pair).prod two).comp (firstTwo_preserves 2)
  have m6 := ((MeasurePreserving.id pair).prod m4).comp (firstTwo_preserves 4)
  have m8 := ((MeasurePreserving.id pair).prod m6).comp (firstTwo_preserves 6)
  have mp := (measurePreserving_prodAssoc pair pair (pair.prod pair)).symm.comp m8
  exact mp

theorem generic : ∀ᵐ x ∂base 8,NoCollinear (raw x) ∧ NoCocircular (raw x) := by
  let e : Fin 8 ≃ Fin 4 × Fin 2 := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm
  let v := fun (_ : Fin 4) => ![((1:ℝ),(0:ℝ)),(0,1)]
  have det : ∀ i, GenericInputMap.det (v i 0) (v i 1)≠0 := by intro i;norm_num [v,GenericInputMap.det]
  filter_upwards [GenericInput.generic e (fun _=>(0,0)) v det] with x h
  have eqn : AffineInputs.locations e (fun _=>(0,0)) v x = raw x := by
    funext i
    fin_cases i <;> simp [AffineInputs.locations,raw,v,e,finProdFinEquiv]
  rwa [eqn] at h

theorem supporting : (base 8).real {x | 0 < area (raw x) 0 1 2 * area (raw x) 0 1 3} =
    1/2+Real.arcsin (1/3)/Real.pi := by
  have hm : MeasurableSet GaussianPlanarEdge.supporting := by
    unfold GaussianPlanarEdge.supporting orient
    apply measurableSet_lt <;> fun_prop
  exact (congrArg ENNReal.toReal (samples_preserves.measure_preimage (s := GaussianPlanarEdge.supporting)
    hm.nullMeasurableSet)).trans supporting_probability

end
end MostLikelyDelaunay.GaussianFourCoordinates
