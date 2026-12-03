-- Supports "Heavy tails with finite logarithmic moments and no positive radial moment" in the paper.
import MostLikelyDelaunay.RadialHardness
import MostLikelyDelaunay.Constant

namespace MostLikelyDelaunay.HeavyTailsAdmissible
open SingleSchedule Reduction DecoderBits DecoderFaces RadialCorrectness
open Preprocessing Specification OraclePrograms GraphShape GridEdgeListProducer
open MeasureTheory FaceCost RadialHardness
open scoped DictPrimitives

structure Admissible (ν : Measure ℂ) (f : ℂ → ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  measurable : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  bounded : ∃ K : ℝ, ∀ z, f z ≤ K
  radial : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w
  density : ν = volume.withDensity (fun z => ENNReal.ofReal (f z))
  tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)

theorem Admissible.one_call_reduction {ν : Measure ℂ} {f : ℂ → ℝ} (h : Admissible ν f) :
    ∃ (F : Constants) (C k : ℕ), ∀ g : Graph,
      let p := prepare F g.raw
      let Q := semantic F g
      p.val.1 = List.ofFn Q.centres ∧ Function.Injective Q.centres ∧
      GenericPosition.general (Finset.univ.image Q.centres) ∧
      width p.val + p.cost ≤ C * (bits g + 1) ^ k ∧
      ∀ oracle : Oracle, ModalReply ν Q (oracle p.val.1) →
        let prog := reduction F g.raw
        calls oracle prog = 1 ∧ Original.maximum g.raw (evaluate oracle prog).val.toFinset ∧
        (evaluate oracle prog).cost ≤ C * (bits g + 1) ^ k := by
  have := h.prob
  obtain ⟨K, hK⟩ := h.bounded
  exact RadialHardness.radial_one_call_reduction ν h.measurable h.nonneg hK h.radial h.density h.tail

theorem Admissible.constant_factor_reduction {ν : Measure ℂ} {f : ℂ → ℝ} (h : Admissible ν f) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ (F : Constants) (k C d : ℕ), Relative.ReductionAt ν (fun _ => c) F k C d := by
  have := h.prob
  obtain ⟨K, hK⟩ := h.bounded
  exact Relative.constant_factor ν h.measurable h.nonneg hK h.radial h.density h.tail hc hc1

theorem Admissible.decaying {ν : Measure ℂ} {f : ℂ → ℝ} (h : Admissible ν f) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (F : Constants) (k C d : ℕ),
      Relative.ReductionAt ν (Relative.fraction ε) F k C d := by
  have := h.prob
  obtain ⟨K, hK⟩ := h.bounded
  exact Relative.decaying_factor ν h.measurable h.nonneg hK h.radial h.density h.tail hε hε1

end MostLikelyDelaunay.HeavyTailsAdmissible
