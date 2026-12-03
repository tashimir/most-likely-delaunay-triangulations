-- Supports "The most probable convex hull" in the paper.
import Mathlib.MeasureTheory.Integral.Prod
import MostLikelyDelaunay.HullCyclic
import MostLikelyDelaunay.HullEvents

namespace MostLikelyDelaunay.HullCyclicEvents

open Set MeasureTheory IncirclePolynomial HullLabelDecoder HullCyclic

variable {I A Ω : Type*} [MeasurableSpace Ω]

private theorem turn_measurable {p : I → Ω → Point} (hp : ∀ i, Measurable (p i)) (a b c : I) :
    MeasurableSet {ω | 0 < orient (p a ω) (p b ω) (p c ω)} := by
  apply measurableSet_lt measurable_const
  unfold orient
  exact (((hp b).fst.sub (hp a).fst).mul ((hp c).snd.sub (hp a).snd)).sub
    (((hp b).snd.sub (hp a).snd).mul ((hp c).fst.sub (hp a).fst))

theorem supported_event [Countable I] {p : I → Ω → Point} (hp : ∀ i, Measurable (p i))
    (xs : List I) : MeasurableSet {ω | supported (fun i => p i ω) xs} := by
  classical
  by_cases hxs : 3 ≤ xs.length ∧ xs.Nodup
  · have eqn : {ω | supported (fun i => p i ω) xs} =
        ⋂ a : I, ⋂ b : I, ⋂ (_ : (a,b) ∈ edges xs),
          ({ω : Ω | a ≠ b} ∩
            ⋂ c : I, ⋂ (_ : c ≠ a), ⋂ (_ : c ≠ b), {ω | 0 < orient (p a ω) (p b ω) (p c ω)}) := by
      ext ω
      simp [supported, hxs.1, hxs.2]
    rw [eqn]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => (MeasurableSet.const _).inter
        (MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun _ => turn_measurable hp a b c)
  · have eqn : {ω | supported (fun i => p i ω) xs} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ h => hxs ⟨h.1,h.2.1⟩
    rw [eqn]
    exact MeasurableSet.empty

theorem boundary_event [Countable A] [Countable I] {p : A ⊕ I → Ω → Point}
    (hp : ∀ i, Measurable (p i)) (h : Boundary A I) :
    MeasurableSet {ω | realizes (fun i => p i ω) h} := by
  have eqn : {ω | realizes (fun i => p i ω) h} =
      ⋃ xs : List (A ⊕ I), ⋃ (_ : boundary xs = h), {ω | supported (fun i => p i ω) xs} := by
    ext ω
    simp [realizes]
  rw [eqn]
  exact MeasurableSet.iUnion fun xs => MeasurableSet.iUnion fun _ => supported_event hp xs

end MostLikelyDelaunay.HullCyclicEvents
