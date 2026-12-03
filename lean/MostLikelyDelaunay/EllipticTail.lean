-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.EllipticRanges
import MostLikelyDelaunay.LogConfinementProbability

namespace MostLikelyDelaunay.EllipticTail
open MeasureTheory LogConfinement

theorem same_exponent (ν : Measure ℂ) [IsProbabilityMeasure ν] (M : ℂ →L[ℝ] ℂ)
    {C : ℕ} {γ : ℚ} (hg : 0<γ)
    (tail_le : ∀ s : ℕ, 1≤s → tail ν norm s ≤ C/(s:ℝ)^(γ:ℝ)) :
    ∃ D : ℕ, 1≤D ∧ ∀ s : ℕ, 1≤s → tail (ν.map M) norm s ≤ D/(s:ℝ)^(γ:ℝ) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ‖M‖ (by norm_num : (1:ℝ)<2)
  have g : 0<(γ:ℝ) := by exact_mod_cast hg
  let bnd := max ((2*((k:ℝ)+1))^(γ:ℝ)) (C*(2:ℝ)^(γ:ℝ))
  let D := max 1 ⌈bnd⌉₊
  have cap : bnd ≤ (D:ℝ) := (Nat.le_ceil bnd).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have b₁ : (2*((k:ℝ)+1))^(γ:ℝ) ≤ D := (le_max_left ..).trans cap
  have b₂ : C*(2:ℝ)^(γ:ℝ) ≤ D := (le_max_right ..).trans cap
  refine ⟨D,le_max_left ..,fun s hs => ?_⟩
  have pos : 0<(s:ℝ) := by exact_mod_cast hs
  apply (le_div_iff₀ (Real.rpow_pos_of_pos pos _)).2
  have mapped : IsProbabilityMeasure (ν.map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).2 inferInstance
  by_cases large : 2*k+1≤s
  · let l := s-k
    have hl : 1≤l := by dsimp [l];omega
    have hls : l+k=s := by dsimp [l];omega
    have sl : (s:ℝ)≤2*(l:ℝ) := by exact_mod_cast (show s≤2*l by dsimp [l];omega)
    have lp : 0<(l:ℝ) := by exact_mod_cast hl
    have event : tail (ν.map M) norm s ≤ tail ν norm l := by
      unfold tail
      rw [measureReal_def,Measure.map_apply M.continuous.measurable (measurableSet_lt measurable_const continuous_norm.measurable)]
      change ν.real (M ⁻¹' {z : ℂ | (2:ℝ)^s<‖z‖}) ≤ _
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      change (2:ℝ)^s<‖M z‖ at hz
      change (2:ℝ)^l<‖z‖
      by_contra! fail
      have bound := (M.le_opNorm z).trans (mul_le_mul hk.le fail (norm_nonneg _) (by positivity))
      rw [←pow_add,add_comm k l,hls] at bound
      exact (not_lt_of_ge bound) hz
    have ra := Real.rpow_le_rpow pos.le sl g.le
    rw [Real.mul_rpow (by norm_num) lp.le] at ra
    calc
      _ ≤ tail ν norm l*((2:ℝ)^(γ:ℝ)*(l:ℝ)^(γ:ℝ)) :=
        mul_le_mul event ra (Real.rpow_nonneg pos.le _) (measureReal_nonneg)
      _ = (tail ν norm l*(l:ℝ)^(γ:ℝ))*(2:ℝ)^(γ:ℝ) := by ring
      _ ≤ C*(2:ℝ)^(γ:ℝ) := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (Real.rpow_pos_of_pos lp _)).1 (tail_le l hl)) (by positivity)
      _ ≤ D := b₂
  · have sl : (s:ℝ)≤2*((k:ℝ)+1) := by exact_mod_cast (show s≤2*(k+1) by omega)
    have prob : tail (ν.map M) norm s≤1 := by unfold tail;simp
    exact (mul_le_mul_of_nonneg_right prob (Real.rpow_nonneg pos.le _)).trans
      (by rw [one_mul];exact (Real.rpow_le_rpow pos.le sl g.le).trans b₁)

theorem tailLaw (ν : Measure ℂ) [IsProbabilityMeasure ν] (M : ℂ →L[ℝ] ℂ)
    (h : TailLaw (tail ν norm)) : TailLaw (tail (ν.map M) norm) := by
  obtain ⟨C,_,γ,hg,estimate⟩ := h
  obtain ⟨D,one,estimate'⟩ := same_exponent ν M hg estimate
  exact ⟨D,one,γ,hg,estimate'⟩

end MostLikelyDelaunay.EllipticTail
