-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.Grid
import MostLikelyDelaunay.HistogramRecovery

namespace MostLikelyDelaunay.PromisesIdeal
open MeasureTheory ProbabilityTheory Reduction Planar GaussianBins TypeMaximum
open GridCurves

abbrev Valid (s : ℕ) := ↥(types (s+1))

noncomputable def name {s : ℕ} (o : Option (Faces (s+1))) : Valid s := by
  classical
  exact if h : ∃ t : Valid s, o=some t.val then h.choose else
    ⟨Fallback.faces _, (mem_types _).2 (Fallback.valid_fallback _)⟩

theorem name_some {s : ℕ} (t : Valid s) : name (some t.val)=t := by
  classical
  have h : ∃ u : Valid s,some t.val=some u.val:=⟨t,rfl⟩
  simp only [name,dite_eq_left h]
  exact Subtype.ext (Option.some.inj h.choose_spec).symm

noncomputable def observation {s : ℕ} (c : Centres s) (v : Columns s) (z : Fin (SeedDim s)→ℝ) :
    Valid s := name (original c v z)

local instance {s : ℕ} : MeasurableSpace (Option (Faces (s+1))) := ⊤
local instance {s : ℕ} : MeasurableSingletonClass (Option (Faces (s+1))) := ⟨fun _=>trivial⟩
local instance {s : ℕ} : MeasurableSpace (Valid s) := ⊤
local instance {s : ℕ} : MeasurableSingletonClass (Valid s) := ⟨fun _=>trivial⟩

private theorem measurable {s : ℕ} (c : Centres s) (v : Columns s) : Measurable (observation c v) :=
  (measurable_of_finite name).comp (TypeClassifier.measurable.comp
    (AffineInputs.measurable (coords s) (fun j=>realPoint (c j)) (fun j k=>realPoint (v j k))))

theorem law {s : ℕ} (c : Centres s) (v : Columns s)
    (h : ∀ j, GenericInputMap.det (realPoint (v j 0)) (realPoint (v j 1)) ≠ 0)
    (t : Valid s) : (Grid.Law s).real (observation c v ⁻¹' {t}) = probability (original c v) t.val := by
  apply measureReal_congr
  have nul := GenericInput.bottom_zero (coords s) (fun i=>realPoint (c i))
    (fun i j=>realPoint (v i j)) h
  have good : ∀ᵐ z ∂Grid.Law s, original c v z≠none := by
    change (Grid.Law s) {z | original c v z=none}=0 at nul
    simpa only [ae_iff,ne_eq,not_not] using nul
  filter_upwards [good] with z hz
  rcases e : original c v z with _|u
  · exact (hz e).elim
  · have valid := Fallback.valid_observed _ e
    let a : Valid s:=⟨u,(mem_types _).2 valid⟩
    have named : observation c v z=a := by
      change name (original c v z)=a
      rw [e]
      exact name_some a
    simp only [Set.mem_preimage,Set.mem_singleton_iff,named,e,Option.some.injEq]
    exact propext ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

set_option maxHeartbeats 800000 in

theorem ideal {s N : ℕ} (c : Centres s) (v : Columns s)
    (h : ∀ j, GenericInputMap.det (realPoint (v j 0)) (realPoint (v j 1)) ≠ 0)
    (target : Valid s) {g δ : ℝ} (hp : 0<probability (original c v) target.val)
    (hg : 0<g) (hd : 0<δ) (hd' : δ≤1)
    (gap : ∀ u : Valid s,u≠target →
      probability (original c v) u.val≤(1-g)*probability (original c v) target.val)
    (size : 20/(probability (original c v) target.val*g^2)*
      Real.log (2*((types (s+1)).card:ℝ)/δ)≤N) :
    1-δ ≤ (Measure.pi fun _ : Fin N=>Grid.Law s).real
      {z | ∀ u : Valid s, u≠target →
        HistogramBound.count (fun i=>observation c v (z i)) u <
        HistogramBound.count (fun i=>observation c v (z i)) target} := by
  classical
  let μ:=Grid.Law s
  let p:=fun t : Valid s => probability (original c v) t.val
  have total : ∑ t,p t=1 := by
    have probSum := sum_measureReal_preimage_singleton (μ:=μ) (Finset.univ : Finset (Valid s))
      (fun t _=>(measurable c v) (measurableSet_singleton t))
    change (∑ t : Valid s, (μ.real (observation c v ⁻¹' {t})))=_ at probSum
    calc
      ∑ t,p t = ∑ t : Valid s, μ.real (observation c v ⁻¹' {t}) :=
        Finset.sum_congr rfl (fun t _=>(law c v h t).symm)
      _ = μ.real (observation c v ⁻¹' (Finset.univ : Finset (Valid s))) := probSum
      _ = 1 := by simp [measureReal_def,μ]
  have laws (i : Fin N) (t : Valid s) :
      (Measure.pi fun _ : Fin N=>μ).real ((fun z=>observation c v (z i)) ⁻¹' {t})=p t := by
    have ev:=measurePreserving_eval (fun _ : Fin N=>μ) i
    change (Measure.pi (fun _ : Fin N=>μ)).real ((Function.eval i) ⁻¹' (observation c v ⁻¹' {t}))=p t
    exact (ev.measureReal_preimage ((measurable c v)
      (measurableSet_singleton t)).nullMeasurableSet).trans (law c v h t)
  apply HistogramRecovery.empirical_mode_recovery _ _
    (fun i=>(measurable c v).comp (measurable_pi_apply i))
    (iIndepFun_pi (μ:=fun _ : Fin N=>μ) (X:=fun _=>observation c v)
      (fun _=>(measurable c v).aemeasurable)) p laws (fun t=>measureReal_nonneg) total
    target hp hg hd hd' gap
  simpa only [Fintype.card_coe] using size

end MostLikelyDelaunay.PromisesIdeal
