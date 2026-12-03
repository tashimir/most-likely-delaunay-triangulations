-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GenericInputMeasure
import MostLikelyDelaunay.GenericInputMap

namespace MostLikelyDelaunay.GenericInput
open MeasureTheory ProbabilityTheory GenericInputMap GenericInputMeasure
open IncirclePolynomial StabilityGeneric StabilityFaces

theorem generic {m n : ℕ} (e : Fin m ≃ Fin n × Fin 2) (c : Fin n→Point) (v : Fin n→Fin 2→Point)
    (h : ∀ j, det (v j 0) (v j 1)≠0) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m=>gaussianReal 0 1),
      NoCollinear (AffineInputs.locations e c v x) ∧ NoCocircular (AffineInputs.locations e c v x) := by
  let E:=(equiv e v h).toContinuousLinearEquiv
  filter_upwards [generic_linear c E] with x both
  have eqn : AffineInputs.locations e c v x=fun i=>point (c i) 1 (E x i) := by
    funext i
    apply Prod.ext
    · change (c i).1+_*_+_*_=(c i).1+1*(_*_+_*_)
      ring
    · change (c i).2+_*_+_*_=(c i).2+1*(_*_+_*_)
      ring
  simpa only [eqn] using both

theorem bottom_zero {m n : ℕ} (e : Fin m ≃ Fin n × Fin 2) (c : Fin n→Point) (v : Fin n→Fin 2→Point)
    (h : ∀ j, det (v j 0) (v j 1)≠0) :
    (Measure.pi (fun _ : Fin m=>gaussianReal 0 1))
      {x | TypeClassifier.classify (AffineInputs.locations e c v x)=none}=0 := by
  have good := generic e c v h
  have nz : ∀ᵐ x ∂Measure.pi (fun _ : Fin m=>gaussianReal 0 1),
      TypeClassifier.classify (AffineInputs.locations e c v x)≠none := by
    filter_upwards [good] with x hx
    simp [TypeClassifier.geometric,hx]
  simpa only [ae_iff,ne_eq,not_not] using nz

end MostLikelyDelaunay.GenericInput
