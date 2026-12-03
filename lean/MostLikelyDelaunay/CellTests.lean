-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Signs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.CellTests

open MostLikelyDelaunay.Cycles

abbrev CycleNoise (C : Type*) := ((C → ℝ) × (C → ℝ)) × (C → ℝ)

structure LinearCycle (C : Type*) where
  predecessor : C → C
  a : C → ℝ
  b : C → ℝ
  c : C → ℝ
  field : C → ℝ

variable {C : Type*}

def LinearCycle.value (g : LinearCycle C) (x : CycleNoise C) (q : C) : ℝ :=
  g.a q * x.1.1 q + g.b q * x.1.1 (g.predecessor q) +
    g.c q * x.1.2 q - x.2 q + g.field q

noncomputable def LinearCycle.positive (g : LinearCycle C) (x : CycleNoise C) (q : C) : Bool :=
  if 0 < g.value x q then true else false

theorem LinearCycle.measurable_value (g : LinearCycle C) (q : C) :
    Measurable (fun x => g.value x q) := by
  unfold LinearCycle.value
  fun_prop

theorem LinearCycle.measurable_positive (g : LinearCycle C) (q : C) :
    Measurable (fun x => g.positive x q) :=
  Measurable.ite (measurableSet_lt measurable_const (g.measurable_value q))
    measurable_const measurable_const

noncomputable def cycleNoiseLaw (ν : Measure ℝ) (C : Type*) [Fintype C] : Measure (CycleNoise C) :=
  let m := Measure.pi (fun _ : C => ν)
  (m.prod m).prod m

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] [Fintype C] :
    IsProbabilityMeasure (cycleNoiseLaw ν C) := by
  unfold cycleNoiseLaw
  infer_instance

theorem LinearCycle.ae_value_ne_zero [Fintype C] (g : LinearCycle C)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (q : C) :
    ∀ᵐ x ∂cycleNoiseLaw ν C, g.value x q ≠ 0 := by
  unfold cycleNoiseLaw
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · filter_upwards with uv
    let d := g.a q * uv.1 q + g.b q * uv.1 (g.predecessor q) +
      g.c q * uv.2 q + g.field q
    have h : ∀ᵐ z ∂Measure.pi (fun _ : C => ν), z q ≠ d :=
      (measurePreserving_eval (fun _ : C => ν) q).quasiMeasurePreserving.ae (ν.ae_ne d)
    filter_upwards [h] with z hz
    change g.a q * uv.1 q + g.b q * uv.1 (g.predecessor q) +
      g.c q * uv.2 q - z q + g.field q ≠ 0
    intro hzero
    apply hz
    dsimp [d]
    linarith
  · exact (measurableSet_eq_fun (g.measurable_value q) measurable_const).compl

theorem bridgeFree_linearTests {V : Type*} [Fintype V] {C : V → Type*} [∀ v, Fintype (C v)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (g : (v : V) → LinearCycle (C v))
    (s : Sigma C → Bool) :
    (∑ A ∈ (Finset.univ : Finset (Sigma C)).powerset,
      ∫ x, ∏ q ∈ A, signPair (s q) (cycleReadout (fun v => (g v).positive) x q)
        ∂Measure.pi (fun v => cycleNoiseLaw ν (C v))) =
      ∏ v, cycleFactor (fun i => cycleNoiseLaw ν (C i)) (fun i => (g i).positive) s v := by
  exact MostLikelyDelaunay.Signs.bridgeFree_integral_expansion _ _
    (fun v q => (g v).measurable_positive q) s

end MostLikelyDelaunay.CellTests
