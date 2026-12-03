-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.StandaloneFailureBound
import MostLikelyDelaunay.StandaloneAmplifiedFailure
import MostLikelyDelaunay.RepeatedCorrect

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MostLikelyDelaunay.StandaloneEveryGraph

open GridEdgeListProducer GridSparseLabels SingleConstruction

theorem failure_bound_every_graph (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : SingleSchedule.Constants, ∀ g : GraphShape.Graph, g.raw ≠ [] →
      let A := GraphShape.template g
      let Q := Specification.semantic F g
      let cap := SingleSchedule.bound F g.raw
      let s := SingleSchedule.index F g.raw
      let τ : ℝ := SingleSchedule.tolerance F A
      let β : ℝ := SingleSchedule.beta F g.raw
      let Lg : ℝ := F.density
      let M : ℝ := SingleSchedule.count A cap
      let n : ℝ := Q.n
      let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
      let Pstar := ∏ b, StandaloneLayout.peak
        (Measure.pi (fun _ : StandaloneConstruction.Site g.raw cap => ν))
        (StandaloneConstruction.signs A cap) b
      let pbar := fun T : Reduction.Faces Q.n =>
        (Measure.pi (fun _ : Fin Q.n => ν)).real (Reduction.observed Q.centres ⁻¹' {T})
      (∀ T, ¬ Original.maximum g.raw (Q.decode T) →
        pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ 1 * Pstar + 2 * Lg * M * τ) ∧
      (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  obtain ⟨F,μ,P,law,V⟩ := SingleSchedule.from_law ν hm pos upper radial density tail
  let := P
  have ac : ν ≪ volume := by rw [density]; exact withDensity_absolutelyContinuous _ _
  refine ⟨F,fun g ne => ?_⟩
  have v : Fin (names g.raw).length :=
    ⟨0,Nat.pos_of_ne_zero ((Specification.no_vertices g.raw).not.mpr ne)⟩
  have e : Specification.semantic F g = SingleGuard.geometric (GraphShape.template g) F :=
    ite_eq_right ne
  dsimp only
  rw [e]
  exact StandaloneFailureBound.construction_failure_bound (GraphShape.template g) F ν μ V law tail ac
    g.degree g.simple v

theorem repeated_failure_bound_every_graph (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : SingleSchedule.Constants, ∀ (k : ℕ) (g : GraphShape.Graph), g.raw ≠ [] →
      let A := GraphShape.template g
      let r := (RepeatedCorrect.parameters F k g).reps
      let c := RepeatedSchedule.target (RepeatedCorrect.parameters F k g).h
      let code := RepeatedCorrect.code F k g
      let Q := RepeatedCorrect.semantic F k g
      let s := ProbSchedule.index F g.raw code
      let τ : ℝ := ProbSchedule.tolerance F A code c
      let β : ℝ := SingleSchedule.beta F g.raw
      let Lg : ℝ := F.density
      let M : ℝ := GeomSize.count A code
      let n : ℝ := Q.n
      let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
      let Pstar := ∏ b, StandaloneLayout.peak
        (Measure.pi (fun _ : StandaloneAmplified.Site g.raw code => ν))
        (StandaloneAmplified.signs A code) b
      let pbar := fun T : Reduction.Faces Q.n =>
        (Measure.pi (fun _ : Fin Q.n => ν)).real (Reduction.observed Q.centres ⁻¹' {T})
      1 ≤ r ∧
      (∀ T, ¬ Original.maximum g.raw (Q.decode T) →
        pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ r * Pstar + 2 * Lg * M * τ) ∧
      (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  obtain ⟨F,μ,P,law,V⟩ := SingleSchedule.from_law ν hm pos upper radial density tail
  let := P
  have ac : ν ≪ volume := by rw [density]; exact withDensity_absolutelyContinuous _ _
  refine ⟨F,fun k g ne => ?_⟩
  have v : Fin (names g.raw).length :=
    ⟨0,Nat.pos_of_ne_zero ((Specification.no_vertices g.raw).not.mpr ne)⟩
  have hr : 1 ≤ (RepeatedCorrect.parameters F k g).reps := RepeatedSchedule.positive F k _ _
  have hc : 0 < RepeatedSchedule.target (RepeatedCorrect.parameters F k g).h := by
    unfold RepeatedSchedule.target; positivity
  have hc1 : RepeatedSchedule.target (RepeatedCorrect.parameters F k g).h ≤ 1 := by
    unfold RepeatedSchedule.target
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have e : RepeatedCorrect.semantic F k g = ProbSemantic.geometric F (GraphShape.template g)
      (RepeatedCorrect.code F k g) (RepeatedSchedule.target (RepeatedCorrect.parameters F k g).h) :=
    ite_eq_right ne
  have ec : RepeatedCorrect.code F k g =
      GeomTable.key (SingleSchedule.bound F g.raw) (RepeatedCorrect.parameters F k g).reps := rfl
  dsimp only
  rw [e,ec]
  exact ⟨hr,StandaloneAmplifiedFailure.repeated_failure_bound (GraphShape.template g) F _ _ ν μ V law tail ac
    g.degree g.simple v hr hc hc1⟩

end MostLikelyDelaunay.StandaloneEveryGraph
