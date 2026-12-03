-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.LogConfinementProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Set Filter

namespace MostLikelyDelaunay.LogConfinement

variable {Ω : Type*} [MeasurableSpace Ω]

def HasMoment (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ a : ℝ, 0<a ∧ Integrable (fun x => (Real.log (1+X x))^a) μ

theorem moment_to_tail (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : ∀ x, 0≤X x) (h : HasMoment μ X) : TailLaw (tail μ X) := by
  obtain ⟨a,ha,hi⟩ := h
  obtain ⟨γ,hγ,hγa⟩ := exists_rat_btwn ha
  let I := ∫ x, (Real.log (1+X x))^a ∂μ
  let L := (Real.log 2)^a
  have lpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lp : 0<L := Real.rpow_pos_of_pos lpos _
  let C := max 1 ⌈I/L⌉₊
  have ci : I/L ≤ (C:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_max_right 1 _)
  refine ⟨C,le_max_left ..,γ,by exact_mod_cast hγ,fun s hs => ?_⟩
  have sp : 0<(s:ℝ) := by exact_mod_cast hs
  have logpos (x : Ω) : 0≤Real.log (1+X x) := Real.log_nonneg (by linarith [hX x])
  have ev : {x | (2:ℝ)^s<X x} ⊆ {x | (s:ℝ)^a*L≤(Real.log (1+X x))^a} := by
    intro x hx
    have le : (2:ℝ)^s≤1+X x := by change (2:ℝ)^s<X x at hx; linarith
    have logle := Real.log_le_log (by positivity : (0:ℝ)<2^s) le
    rw [Real.log_pow] at logle
    change (s:ℝ)^a*L≤(Real.log (1+X x))^a
    have powle := Real.rpow_le_rpow (mul_nonneg sp.le lpos.le) logle ha.le
    simpa only [Real.mul_rpow sp.le lpos.le,L] using powle
  have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => Real.rpow_nonneg (logpos x) a)
    hi ((s:ℝ)^a*L)
  have est := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) ev)
    (show 0≤(s:ℝ)^a*L by positivity)).trans mk
  change (s:ℝ)^a*L*tail μ X s ≤ I at est
  have smaller := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs : (1:ℝ)≤s) hγa.le
  have mul := mul_le_mul_of_nonneg_right smaller (show 0≤tail μ X s from measureReal_nonneg)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos sp _)).2
  have ci' := (div_le_iff₀ lp).1 ci
  exact le_trans (by linarith only [mul] : tail μ X s * (s:ℝ)^(γ:ℝ) ≤ (s:ℝ)^a*tail μ X s)
    ((le_of_mul_le_mul_right (a:=L) (by linarith only [est,ci']) lp))

end MostLikelyDelaunay.LogConfinement
