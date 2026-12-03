-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Reduction
import MostLikelyDelaunay.StabilityCocircular

namespace MostLikelyDelaunay.TypeEvents
open MeasureTheory Reduction StabilityFaces StabilityGeneric IncirclePolynomial

noncomputable def locations {n : ℕ} (y : Fin n→GridCurves.Point) (x : Fin n→ℂ) (i : Fin n) : Point :=
  (((y i).1:ℝ)+(x i).re,((y i).2:ℝ)+(x i).im)

theorem generic {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (ac : ν≪volume) (y : Fin n→GridCurves.Point) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n=>ν),NoCollinear (locations y x) ∧ NoCocircular (locations y x) := by
  have h:=no_collinear ν ac (fun i=>GridCurves.realPoint (y i)) (by norm_num : (1:ℝ)≠0)
  have k:=no_cocircular ν ac (fun i=>GridCurves.realPoint (y i)) (by norm_num : (1:ℝ)≠0)
  unfold locations
  simpa only [point,GridCurves.realPoint,one_mul] using h.and k

theorem triangle_event {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (ac : ν≪volume)
    (y : Fin n→GridCurves.Point) (F : Finset (Fin n)) :
    NullMeasurableSet {x | F∈observed y x} (Measure.pi (fun _ : Fin n=>ν)) := by
  classical
  by_cases three : F.card=3
  · obtain ⟨a,b,c,ab,ac',bc,rfl⟩:=Finset.card_eq_three.mp three
    let E (i : Fin n) := {x | area (locations y x) a b c*test (locations y x) a b c i≤0}
    have meas (i) : MeasurableSet (E i) := by
      apply measurableSet_le _ measurable_const
      unfold area test locations incircle orient normSq
      fun_prop
    apply (MeasurableSet.iInter meas).nullMeasurableSet.congr
    filter_upwards [generic ν ac y] with x g
    apply propext
    rw [Set.mem_iInter]
    exact (triangle_iff (locations y x) (g.1 a b c ab ac' bc)).symm
  · have eq : {x | F∈observed y x}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x inF
      change F∈LocalFaces.labelledTriangles (locations y x) Finset.univ at inF
      exact three (Finset.mem_filter.mp inF).2.1
    rw [eq];exact nullMeasurableSet_empty

theorem event {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (ac : ν≪volume)
    (y : Fin n→GridCurves.Point) (T : Faces n) :
    NullMeasurableSet ((observed y) ⁻¹' {T}) (Measure.pi (fun _ : Fin n=>ν)) := by
  classical
  let E (F : Finset (Fin n)) : Set (Fin n→ℂ) := {x | F∈observed y x}
  have meas (F : Finset (Fin n)) : NullMeasurableSet (if F∈T then E F else (E F)ᶜ) (Measure.pi (fun _ : Fin n=>ν)) := by
    split <;> first | exact triangle_event ν ac y F | exact (triangle_event ν ac y F).compl
  have eq : (observed y) ⁻¹' {T} = ⋂ F, if F∈T then E F else (E F)ᶜ := by
    ext x
    change observed y x=T ↔ _
    rw [Finset.ext_iff,Set.mem_iInter]
    apply forall_congr'
    intro F
    by_cases h : F∈T <;> simp [h,E]
  rw [eq]
  exact NullMeasurableSet.iInter meas

end MostLikelyDelaunay.TypeEvents
