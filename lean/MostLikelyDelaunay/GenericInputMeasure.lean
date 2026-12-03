-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.NormalCDF
import MostLikelyDelaunay.TypeClassifier
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace MostLikelyDelaunay.GenericInputMeasure
open MeasureTheory ProbabilityTheory StabilityGeneric StabilityFaces
open IncirclePolynomial

noncomputable section

theorem product_ac {A : Type*} [MeasurableSpace A] {n : ℕ} (μ ν : Fin n→Measure A)
    [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)] (h : ∀ i,μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
    have tail := ih (fun j => μ ((0 : Fin (n+1)).succAbove j))
      (fun j => ν ((0 : Fin (n+1)).succAbove j)) (fun j => h _)
    have both := (h 0).prod tail
    have mapped := e.symm.measurableEmbedding.absolutelyContinuous_map both
    rwa [(measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      (measurePreserving_piFinSuccAbove ν 0).symm.map_eq] at mapped

def reference : Measure ℂ :=
  (((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm)

instance : IsProbabilityMeasure reference := by unfold reference; infer_instance

theorem reference_equivalent : reference ≪ volume ∧ volume ≪ reference := by
  let e:=Complex.measurableEquivRealProd.symm
  have a:=gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero
  have b:=gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero
  have forward := e.measurableEmbedding.absolutelyContinuous_map (a.prod a)
  have backward := e.measurableEmbedding.absolutelyContinuous_map (b.prod b)
  have h : (volume.prod volume).map e=volume := Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [h] at forward backward
  exact ⟨forward,backward⟩

theorem generic_volume {n : ℕ} (c : Fin n→Point) :
    ∀ᵐ z : Fin n→ℂ ∂volume,NoCollinear (fun i => point (c i) 1 (z i)) ∧
      NoCocircular (fun i => point (c i) 1 (z i)) := by
  have h:=reference_equivalent
  exact (product_ac (fun _ : Fin n => (volume : Measure ℂ)) (fun _ => reference) (fun _ => h.2)).ae_le
    ((no_collinear reference h.1 c (by norm_num : (1:ℝ)≠0)).and
     (no_cocircular reference h.1 c (by norm_num : (1:ℝ)≠0)))

theorem generic_linear {m n : ℕ} (c : Fin n→Point)
    (E : (Fin m→ℝ) ≃L[ℝ] (Fin n→ℂ)) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m=>gaussianReal 0 1),
      NoCollinear (fun i=>point (c i) 1 (E x i)) ∧ NoCocircular (fun i=>point (c i) 1 (E x i)) := by
  have h : Measure.QuasiMeasurePreserving E volume volume :=
    ⟨E.continuous.measurable,Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  exact (product_ac (fun _ : Fin m=>gaussianReal 0 1) (fun _=>(volume : Measure ℝ))
    (fun _=>gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero)).ae_le (h.ae (generic_volume c))

end
end MostLikelyDelaunay.GenericInputMeasure
