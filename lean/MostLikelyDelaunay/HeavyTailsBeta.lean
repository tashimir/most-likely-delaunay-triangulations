-- Supports "Heavy tails with finite logarithmic moments and no positive radial moment" in the paper.
import MostLikelyDelaunay.HeavyTailsRadial
import MostLikelyDelaunay.HeavyTailsAdmissible
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.HeavyTailsBeta
open HeavyTailsRadial HeavyTailsAdmissible

noncomputable def profile (β r : ℝ) : ℝ :=
  if r ≤ 1 then (1 - Real.exp (-1)) / Real.pi
  else if Real.exp 1 ≤ r then
    β / (2 * Real.pi * r ^ 2) * Real.log r ^ (β - 1) * Real.exp (-(Real.log r ^ β))
  else 0

noncomputable def density (β : ℝ) (z : ℂ) : ℝ := profile β ‖z‖

noncomputable def law (β : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (density β z))

theorem law_eq (β : ℝ) : law β = RadialProjection.law (fun r => ENNReal.ofReal (profile β r)) := rfl

theorem profile_measurable (β : ℝ) : Measurable (profile β) := by
  unfold profile
  refine Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Ici ?_ measurable_const)
  fun_prop

private theorem one_lt_e : (1:ℝ) < Real.exp 1 := by
  have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith

private theorem log_ge_one {r : ℝ} (hr : Real.exp 1 ≤ r) : 1 ≤ Real.log r := by
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr

private theorem profile_outer {β r : ℝ} (hr : Real.exp 1 ≤ r) :
    profile β r = β / (2 * Real.pi * r ^ 2) * Real.log r ^ (β - 1) * Real.exp (-(Real.log r ^ β)) := by
  unfold profile
  rw [ite_eq_right (not_le.2 (by linarith [one_lt_e])), ite_eq_left hr]

theorem profile_nonneg {β : ℝ} (hβ : 0 < β) (r : ℝ) : 0 ≤ profile β r := by
  unfold profile
  split_ifs with h1 h2
  · have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    exact div_nonneg (by linarith) Real.pi_pos.le
  · have hl := log_ge_one h2
    exact mul_nonneg (mul_nonneg (div_nonneg hβ.le (by positivity)) (Real.rpow_nonneg (by linarith) _))
      (Real.exp_pos _).le
  · exact le_rfl

theorem profile_le_one {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (r : ℝ) : profile β r ≤ 1 := by
  have hpi := Real.two_le_pi
  unfold profile
  split_ifs with h1 h2
  · rw [div_le_one Real.pi_pos]; linarith [Real.exp_pos (-1)]
  · have hl := log_ge_one h2
    have hr : 1 ≤ r := le_trans one_lt_e.le h2
    have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
    have a1 : Real.log r ^ (β - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith)
    have a2 : Real.exp (-(Real.log r ^ β)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (by linarith) _))
    have a3 : β / (2 * Real.pi * r ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hb0 : 0 ≤ Real.log r ^ (β - 1) := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul (mul_le_mul a3 a1 hb0 zero_le_one) a2 (Real.exp_pos _).le (by norm_num)
    linarith
  · exact zero_le_one

private theorem hasDeriv {β r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun s => -Real.exp (-(Real.log s ^ β)))
      (β * Real.log r ^ (β - 1) * Real.exp (-(Real.log r ^ β)) / r) r := by
  have hr0 : r ≠ 0 := by linarith
  have hl : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  have h := (((Real.hasDerivAt_log hr0).rpow_const (p := β) (Or.inl hl)).neg.exp).neg
  convert h using 1
  simp only [Pi.neg_apply]
  ring

private theorem tail_integral {β R : ℝ} (hβ : 0 < β) (hR : 1 < R) :
    ∫⁻ s in Ioi R, ENNReal.ofReal (β * Real.log s ^ (β - 1) * Real.exp (-(Real.log s ^ β)) / s) =
      ENNReal.ofReal (Real.exp (-(Real.log R ^ β))) := by
  have hpos : ∀ x ∈ Ioi R, 0 ≤ β * Real.log x ^ (β - 1) * Real.exp (-(Real.log x ^ β)) / x := by
    intro x hx
    have hx1 : 1 < x := lt_trans hR hx
    exact div_nonneg (mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (Real.log_pos hx1).le _))
      (Real.exp_pos _).le) (by linarith)
  have hlim : Tendsto (fun s => -Real.exp (-(Real.log s ^ β))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => Real.log s ^ β) atTop atTop :=
      (tendsto_rpow_atTop hβ).comp Real.tendsto_log_atTop
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg
  rw [lintegral_Ioi_deriv (hasDeriv hR).continuousAt.continuousWithinAt
    (fun x hx => hasDeriv (lt_trans hR hx)) hpos hlim]
  congr 1; ring

theorem tail_eq {β : ℝ} (hβ : 0 < β) {R : ℝ} (hR : Real.exp 1 ≤ R) :
    law β {z : ℂ | R < ‖z‖} = ENNReal.ofReal (Real.exp (-(Real.log R ^ β))) := by
  have hR1 : 1 < R := lt_of_lt_of_le one_lt_e hR
  rw [law_eq, law_outside _ (profile_measurable β).ennreal_ofReal (by linarith),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← tail_integral hβ hR1]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  have hs' : R < s := hs
  have hs0 : 0 < s := by linarith
  rw [profile_outer (le_trans hR hs'.le), ← ENNReal.ofReal_mul hs0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private theorem inner_integral :
    ∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hx.1.le

theorem isProbability {β : ℝ} (hβ : 0 < β) : IsProbabilityMeasure (law β) := by
  constructor
  have m := (profile_measurable β).ennreal_ofReal
  have he1 : (1:ℝ) ≤ Real.exp 1 := one_lt_e.le
  have tail1 := tail_eq hβ (le_refl (Real.exp 1))
  rw [law_eq, law_outside _ m (by linarith), Real.log_exp, Real.one_rpow] at tail1
  have mid : ∫⁻ s in Ioc 1 (Real.exp 1), ENNReal.ofReal s * ENNReal.ofReal (profile β s) = 0 := by
    apply setLIntegral_Ioc_eq_zero
    intro s hs
    have : profile β s = 0 := by
      unfold profile; rw [ite_eq_right (not_le.2 hs.1), ite_eq_right (not_le.2 hs.2)]
    rw [this, ENNReal.ofReal_zero, mul_zero]
  have hc0 : 0 ≤ (1 - Real.exp (-1)) / Real.pi :=
    div_nonneg (by linarith [Real.exp_le_one_iff.2 (show (-1:ℝ) ≤ 0 by norm_num)]) Real.pi_pos.le
  have inner : ∫⁻ s in Ioc 0 1, ENNReal.ofReal s * ENNReal.ofReal (profile β s) =
      ENNReal.ofReal ((1 - Real.exp (-1)) / Real.pi) * ENNReal.ofReal (1 / 2) := by
    rw [← inner_integral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    rw [show profile β s = (1 - Real.exp (-1)) / Real.pi from ite_eq_left hs.2, mul_comm]
  rw [law_eq, law_univ _ m, setLIntegral_Ioi_split _ zero_le_one, setLIntegral_Ioi_split _ he1,
    mid, zero_add, mul_add, tail1, inner, ← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  rw [show 2 * Real.pi * ((1 - Real.exp (-1)) / Real.pi * (1 / 2)) + Real.exp (-1) = 1 by
    field_simp; ring]
  exact ENNReal.ofReal_one

private theorem tail_two_pow {β : ℝ} (hβ : 0 < β) {s : ℕ} (hs : 2 ≤ s) :
    LogConfinement.tail (law β) norm s = Real.exp (-((s * Real.log 2) ^ β)) := by
  have hpow : Real.exp 1 ≤ (2:ℝ) ^ s := by
    have : (4:ℝ) ≤ 2 ^ s := by
      calc (4:ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
    linarith [exp_one_le_four]
  unfold LogConfinement.tail
  rw [measureReal_def, tail_eq hβ hpow, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_pow]

theorem tail_law_every {β : ℝ} (hβ : 0 < β) (γ : ℚ) (hγ : 0 < γ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s →
      LogConfinement.tail (law β) norm s ≤ C / (s : ℝ) ^ (γ : ℝ) := by
  have := isProbability hβ
  have hγr : (0:ℝ) < γ := by exact_mod_cast hγ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set k : ℝ := (γ : ℝ) / β with hk
  set B : ℝ := (Nat.factorial ⌈k⌉₊ : ℝ) / Real.log 2 ^ (γ : ℝ) with hB
  refine ⟨max 1 ⌈B⌉₊, le_max_left _ _, fun s hs => ?_⟩
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have hC : B ≤ ((max 1 ⌈B⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast le_max_right _ _)
  have hC1 : (1:ℝ) ≤ ((max 1 ⌈B⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)]
  rcases Nat.lt_or_ge s 2 with h1 | h2
  · have : s = 1 := by omega
    subst this
    have ht : LogConfinement.tail (law β) norm 1 ≤ 1 := by unfold LogConfinement.tail; simp
    simpa using ht.trans hC1
  · rw [tail_two_pow hβ h2]
    have hx0 : 0 < (s:ℝ) * Real.log 2 := mul_pos hs0 hl2
    have hy := rpow_mul_exp_neg_le (k := k) (y := ((s:ℝ) * Real.log 2) ^ β)
      (div_nonneg hγr.le hβ.le) (Real.rpow_nonneg hx0.le _)
    have hxk : (((s:ℝ) * Real.log 2) ^ β) ^ k = ((s:ℝ) * Real.log 2) ^ (γ : ℝ) := by
      rw [← Real.rpow_mul hx0.le]; congr 1; rw [hk]; field_simp
    rw [hxk, Real.mul_rpow hs0.le hl2.le] at hy
    have hd : 0 < Real.log 2 ^ (γ : ℝ) := Real.rpow_pos_of_pos hl2 _
    have : Real.exp (-(((s:ℝ) * Real.log 2) ^ β)) * (s:ℝ) ^ (γ : ℝ) ≤ B := by
      rw [hB, le_div_iff₀ hd]; nlinarith [Real.exp_pos (-(((s:ℝ) * Real.log 2) ^ β))]
    exact this.trans hC

theorem tail_law {β : ℝ} (hβ : 0 < β) : LogConfinement.TailLaw (LogConfinement.tail (law β) norm) := by
  obtain ⟨C, hC, h⟩ := tail_law_every hβ 1 one_pos
  exact ⟨C, hC, 1, one_pos, h⟩

private theorem large_exponent {β a : ℝ} (hβ1 : β < 1) (ha : 0 < a) (L : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ L ≤ a * t - t ^ β := by
  have ev1 : ∀ᶠ t in atTop, t ^ (-(1 - β)) < a / 2 :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).eventually (gt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ t in atTop, max 1 (2 * L / a) ≤ t := eventually_ge_atTop _
  obtain ⟨t, h1, h2⟩ := (ev1.and ev2).exists
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) h2
  have ht0 : 0 < t := by linarith
  have hbeta : t ^ β = t ^ (-(1 - β)) * t := by
    rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
  have hb : t ^ β ≤ a / 2 * t := by rw [hbeta]; exact mul_le_mul_of_nonneg_right h1.le ht0.le
  have h3 : 2 * L / a ≤ t := le_trans (le_max_right _ _) h2
  rw [div_le_iff₀ ha] at h3
  exact ⟨t, ht1, by nlinarith⟩

theorem moment_eq_top {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {a : ℝ} (ha : 0 < a) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ a) ∂(law β) = ∞ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro M
  have hM : 0 < (M : ℝ) + 1 := by positivity
  obtain ⟨t, ht1, htM⟩ := large_exponent hβ1 ha (Real.log ((M : ℝ) + 1))
  have hR : Real.exp 1 ≤ Real.exp t := Real.exp_le_exp.2 ht1
  have hR0 : 0 < Real.exp t := Real.exp_pos t
  have meas : AEMeasurable (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ a)) (law β) := by
    fun_prop
  have h1 : ENNReal.ofReal (Real.exp t ^ a) * law β {z : ℂ | Real.exp t < ‖z‖} ≤
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ a) ∂(law β) := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ meas (ENNReal.ofReal (Real.exp t ^ a)))
    exact mul_le_mul_of_nonneg_left (measure_mono fun z hz =>
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR0.le (le_of_lt hz) ha.le)) zero_le
  rw [tail_eq hβ hR, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _)] at h1
  refine le_trans ?_ h1
  have he : Real.exp t ^ a * Real.exp (-(Real.log (Real.exp t) ^ β)) = Real.exp (a * t - t ^ β) := by
    rw [Real.log_exp, Real.rpow_def_of_pos hR0, Real.log_exp, ← Real.exp_add]; ring_nf
  rw [he, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  calc (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
    _ = Real.exp (Real.log ((M : ℝ) + 1)) := (Real.exp_log hM).symm
    _ ≤ Real.exp (a * t - t ^ β) := Real.exp_le_exp.2 htM

theorem not_integrable {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {a : ℝ} (ha : 0 < a) :
    ¬ Integrable (fun z : ℂ => ‖z‖ ^ a) (law β) := by
  intro hi
  have h := hi.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg z) a)] at h
  exact h.ne (moment_eq_top hβ hβ1 ha)

theorem admissible {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) : Admissible (law β) (density β) where
  prob := isProbability hβ
  measurable := (profile_measurable β).comp continuous_norm.measurable
  nonneg := fun _ => profile_nonneg hβ _
  bounded := ⟨1, fun _ => profile_le_one hβ hβ1 _⟩
  radial := fun z w h => by simp only [density, h]
  density := rfl
  tail := tail_law hβ

end MostLikelyDelaunay.HeavyTailsBeta
