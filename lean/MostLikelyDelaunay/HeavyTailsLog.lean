-- Supports "Heavy tails with finite logarithmic moments and no positive radial moment" in the paper.
import MostLikelyDelaunay.HeavyTailsRadial
import MostLikelyDelaunay.HeavyTailsAdmissible

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MostLikelyDelaunay.HeavyTailsLog
open HeavyTailsRadial HeavyTailsAdmissible

noncomputable def profile (η r : ℝ) : ℝ :=
  if Real.exp 1 ≤ r then η / (2 * Real.pi * r ^ 2 * Real.log r ^ (η + 1)) else 0

noncomputable def density (η : ℝ) (z : ℂ) : ℝ := profile η ‖z‖

noncomputable def law (η : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (density η z))

theorem law_eq (η : ℝ) : law η = RadialProjection.law (fun r => ENNReal.ofReal (profile η r)) := rfl

theorem profile_measurable (η : ℝ) : Measurable (profile η) := by
  unfold profile
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private theorem one_lt_e : (1:ℝ) < Real.exp 1 := by
  have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith

private theorem log_ge_one {r : ℝ} (hr : Real.exp 1 ≤ r) : 1 ≤ Real.log r := by
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hr

theorem profile_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 ≤ profile η r := by
  unfold profile
  split_ifs with h
  · have hl := log_ge_one h
    exact div_nonneg hη.le (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  · exact le_rfl

theorem profile_le {η : ℝ} (hη : 0 < η) (r : ℝ) : profile η r ≤ η := by
  unfold profile
  split_ifs with h
  · have hl := log_ge_one h
    have hr : 1 ≤ r := le_trans one_lt_e.le h
    have hpi := Real.two_le_pi
    have a1 : 1 ≤ Real.log r ^ (η + 1) := Real.one_le_rpow hl (by linarith)
    have a2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
    have a3 : 1 ≤ 2 * Real.pi * r ^ 2 := by nlinarith
    have hden : 1 ≤ 2 * Real.pi * r ^ 2 * Real.log r ^ (η + 1) := by nlinarith
    exact div_le_self hη.le hden
  · exact hη.le

private theorem hasDeriv {η r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun s => -(Real.log s ^ (-η))) (η * Real.log r ^ (-η - 1) / r) r := by
  have hr0 : r ≠ 0 := by linarith
  have hl : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  have h := ((Real.hasDerivAt_log hr0).rpow_const (p := -η) (Or.inl hl)).neg
  convert h using 1
  ring

private theorem tail_integral {η R : ℝ} (hη : 0 < η) (hR : 1 < R) :
    ∫⁻ s in Ioi R, ENNReal.ofReal (η * Real.log s ^ (-η - 1) / s) =
      ENNReal.ofReal (Real.log R ^ (-η)) := by
  have hpos : ∀ x ∈ Ioi R, 0 ≤ η * Real.log x ^ (-η - 1) / x := by
    intro x hx
    have hx1 : 1 < x := lt_trans hR hx
    exact div_nonneg (mul_nonneg hη.le (Real.rpow_nonneg (Real.log_pos hx1).le _)) (by linarith)
  have hlim : Tendsto (fun s => -(Real.log s ^ (-η))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp Real.tendsto_log_atTop).neg
  rw [lintegral_Ioi_deriv (hasDeriv hR).continuousAt.continuousWithinAt
    (fun x hx => hasDeriv (lt_trans hR hx)) hpos hlim]
  congr 1; ring

theorem tail_eq {η : ℝ} (hη : 0 < η) {R : ℝ} (hR : Real.exp 1 ≤ R) :
    law η {z : ℂ | R < ‖z‖} = ENNReal.ofReal (Real.log R ^ (-η)) := by
  have hR1 : 1 < R := lt_of_lt_of_le one_lt_e hR
  rw [law_eq, law_outside _ (profile_measurable η).ennreal_ofReal (by linarith),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← tail_integral hη hR1]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  have hs' : R < s := hs
  have hs0 : 0 < s := by linarith
  have hl : 0 < Real.log s := Real.log_pos (by linarith)
  have hL : 0 < Real.log s ^ (η + 1) := Real.rpow_pos_of_pos hl _
  have hp : profile η s = η / (2 * Real.pi * s ^ 2 * Real.log s ^ (η + 1)) := by
    unfold profile; rw [ite_eq_left (le_trans hR hs'.le)]
  rw [hp, ← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -η - 1 = -(η + 1) by ring, Real.rpow_neg hl.le]
  field_simp

theorem isProbability {η : ℝ} (hη : 0 < η) : IsProbabilityMeasure (law η) := by
  constructor
  have m := (profile_measurable η).ennreal_ofReal
  have he0 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have tail1 := tail_eq hη (le_refl (Real.exp 1))
  rw [law_eq, law_outside _ m he0, Real.log_exp, Real.one_rpow, ENNReal.ofReal_one] at tail1
  have low : ∫⁻ s in Ioc 0 (Real.exp 1), ENNReal.ofReal s * ENNReal.ofReal (profile η s) = 0 := by
    apply setLIntegral_Ioc_eq_zero
    intro s hs
    have : profile η s = 0 := by unfold profile; rw [ite_eq_right (not_le.2 hs.2)]
    rw [this, ENNReal.ofReal_zero, mul_zero]
  rw [law_eq, law_univ _ m, setLIntegral_Ioi_split _ he0, low, zero_add, tail1]

theorem tail_small {η : ℝ} (hη : 0 < η) {R : ℝ} (h0 : 0 ≤ R) (hR : R < Real.exp 1) :
    law η {z : ℂ | R < ‖z‖} = 1 := by
  have m := (profile_measurable η).ennreal_ofReal
  have tail1 := tail_eq hη (le_refl (Real.exp 1))
  rw [law_eq, law_outside _ m (Real.exp_pos 1).le, Real.log_exp, Real.one_rpow,
    ENNReal.ofReal_one] at tail1
  have low : ∫⁻ s in Ioc R (Real.exp 1), ENNReal.ofReal s * ENNReal.ofReal (profile η s) = 0 := by
    apply setLIntegral_Ioc_eq_zero
    intro s hs
    have : profile η s = 0 := by unfold profile; rw [ite_eq_right (not_le.2 hs.2)]
    rw [this, ENNReal.ofReal_zero, mul_zero]
  rw [law_eq, law_outside _ m h0, setLIntegral_Ioi_split _ hR.le, low, zero_add, tail1]

noncomputable def T (η R : ℝ) : ℝ := (law η).real {z : ℂ | R < ‖z‖}

theorem T_of_ge {η : ℝ} (hη : 0 < η) {R : ℝ} (hR : Real.exp 1 ≤ R) : T η R = Real.log R ^ (-η) := by
  rw [T, measureReal_def, tail_eq hη hR,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith [log_ge_one hR]) _)]

theorem T_of_lt {η : ℝ} (hη : 0 < η) {R : ℝ} (h0 : 0 ≤ R) (hR : R < Real.exp 1) : T η R = 1 := by
  rw [T, measureReal_def, tail_small hη h0 hR, ENNReal.toReal_one]

private theorem exp_le_two_pow {s : ℕ} (hs : 2 ≤ s) : Real.exp 1 ≤ (2:ℝ) ^ s := by
  have : (4:ℝ) ≤ 2 ^ s := by
    calc (4:ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  linarith [exp_one_le_four]

theorem tail_law_of_le {η : ℝ} (hη : 0 < η) (γ : ℚ) (hγη : (γ : ℝ) ≤ η) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s →
      LogConfinement.tail (law η) norm s ≤ C / (s : ℝ) ^ (γ : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := Real.log 2 ^ (-η) with hBdef
  refine ⟨max 1 ⌈B⌉₊, le_max_left _ _, fun s hs => ?_⟩
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hC : B ≤ ((max 1 ⌈B⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast le_max_right _ _)
  have hC1 : (1:ℝ) ≤ ((max 1 ⌈B⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)]
  have htail : LogConfinement.tail (law η) norm s = T η ((2:ℝ) ^ s) := rfl
  rcases Nat.lt_or_ge s 2 with h1 | h2
  · have : s = 1 := by omega
    subst this
    have := isProbability hη
    have ht : LogConfinement.tail (law η) norm 1 ≤ 1 := by unfold LogConfinement.tail; simp
    simpa using ht.trans hC1
  · rw [htail, T_of_ge hη (exp_le_two_pow h2), Real.log_pow, Real.mul_rpow hs0.le hl2.le]
    have hs' : (s:ℝ) ^ (-η) * (s:ℝ) ^ (γ:ℝ) ≤ 1 := by
      rw [← Real.rpow_add hs0]; exact Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
    have hB : 0 ≤ B := Real.rpow_nonneg hl2.le _
    calc (s:ℝ) ^ (-η) * Real.log 2 ^ (-η) * (s:ℝ) ^ (γ:ℝ) = B * ((s:ℝ) ^ (-η) * (s:ℝ) ^ (γ:ℝ)) := by
          rw [hBdef]; ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hs' hB
      _ ≤ _ := by linarith

theorem tail_law {η : ℝ} (hη : 0 < η) : LogConfinement.TailLaw (LogConfinement.tail (law η) norm) := by
  obtain ⟨γ, hγ0, hγη⟩ := exists_rat_btwn hη
  obtain ⟨C, hC, h⟩ := tail_law_of_le hη γ hγη.le
  exact ⟨C, hC, γ, by exact_mod_cast hγ0, h⟩

theorem tail_law_fails {η : ℝ} (hη : 0 < η) {γ : ℝ} (hγ : η < γ) (C : ℝ) :
    ∃ s : ℕ, 1 ≤ s ∧ C / (s : ℝ) ^ γ < LogConfinement.tail (law η) norm s := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hd : 0 < γ - η := by linarith
  set t : ℝ := (|C| + 1) ^ (γ - η)⁻¹ with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  obtain ⟨s, hs⟩ := exists_nat_gt (max t 2)
  have hs2 : (2:ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs
  have hst : t < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hs0 : (0:ℝ) < s := by linarith
  have hsn : 2 ≤ s := by exact_mod_cast hs2.le
  refine ⟨s, by omega, ?_⟩
  have htail : LogConfinement.tail (law η) norm s = T η ((2:ℝ) ^ s) := rfl
  rw [htail, T_of_ge hη (exp_le_two_pow hsn), Real.log_pow, Real.mul_rpow hs0.le hl2.le,
    div_lt_iff₀ (Real.rpow_pos_of_pos hs0 _)]
  have hpow : |C| + 1 < (s:ℝ) ^ (γ - η) := by
    have := Real.rpow_lt_rpow ht0 hst hd
    rwa [ht, Real.rpow_inv_rpow (by positivity) hd.ne'] at this
  have hB : 1 ≤ Real.log 2 ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl2 hl21 (by linarith)
  have hsplit : (s:ℝ) ^ (-η) * Real.log 2 ^ (-η) * (s:ℝ) ^ γ =
      (s:ℝ) ^ (γ - η) * Real.log 2 ^ (-η) := by
    rw [show γ - η = -η + γ by ring, Real.rpow_add hs0]; ring
  rw [hsplit]
  have hpos : 0 < (s:ℝ) ^ (γ - η) := Real.rpow_pos_of_pos hs0 _
  nlinarith [le_abs_self C]

noncomputable def radius (η : ℝ) (n : ℕ) : ℝ := Real.exp ((64 * n : ℝ) ^ η⁻¹)

theorem e_le_radius {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) : Real.exp 1 ≤ radius η n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.exp_le_exp.2 (Real.one_le_rpow (by linarith) (inv_nonneg.2 hη.le))

theorem T_radius {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) : T η (radius η n) = 1 / (64 * n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < 64 * n := by linarith
  have hη0 := hη.ne'
  rw [T_of_ge hη (e_le_radius hη hn), radius, Real.log_exp, ← Real.rpow_mul hn0.le,
    show η⁻¹ * -η = -1 by field_simp, Real.rpow_neg_one, one_div]

theorem T_le_iff {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    T η R ≤ 1 / (64 * n) ↔ radius η n ≤ R := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < 64 * n := by linarith
  rcases lt_or_ge R (Real.exp 1) with hlt | hge
  · rw [T_of_lt hη hR hlt]
    have : 1 / (64 * (n:ℝ)) < 1 := by rw [div_lt_one hn0]; linarith
    constructor
    · intro h; linarith
    · intro h; linarith [e_le_radius hη hn]
  · have hl : 0 < Real.log R := Real.log_pos (lt_of_lt_of_le one_lt_e hge)
    have hR0 : 0 < R := by linarith [one_lt_e]
    rw [T_of_ge hη hge, radius, ← Real.le_log_iff_exp_le hR0, Real.rpow_neg hl.le, one_div,
      inv_le_inv₀ (Real.rpow_pos_of_pos hl _) hn0]
    exact (Real.rpow_inv_le_iff_of_pos hn0.le hl.le hη).symm

noncomputable def bits (R : ℝ) : ℝ := Real.log (1 + R) / Real.log 2

theorem bits_radius_le {η : ℝ} (hη : 0 < η) :
    ∃ C k : ℕ, ∀ n : ℕ, 1 ≤ n → bits (radius η n) ≤ C * (n : ℝ) ^ k := by
  refine ⟨1 + 2 * 64 ^ ⌈η⁻¹⌉₊, ⌈η⁻¹⌉₊, fun n hn => ?_⟩
  set k : ℕ := ⌈η⁻¹⌉₊
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (1:ℝ) ≤ 64 * n := by linarith
  have hl2 := half_le_log_two
  have hl2p : 0 < Real.log 2 := by linarith
  have ht : (64 * n : ℝ) ^ η⁻¹ ≤ 64 ^ k * (n:ℝ) ^ k := by
    calc (64 * n : ℝ) ^ η⁻¹ ≤ (64 * n : ℝ) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil _)
      _ = 64 ^ k * (n:ℝ) ^ k := by rw [Real.rpow_natCast, mul_pow]
  have hR : 1 ≤ radius η n := le_trans one_lt_e.le (e_le_radius hη hn)
  have hlog : Real.log (1 + radius η n) ≤ Real.log 2 + (64 * n : ℝ) ^ η⁻¹ := by
    calc Real.log (1 + radius η n) ≤ Real.log (2 * radius η n) :=
          Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log (radius η n) := Real.log_mul (by norm_num) (by linarith)
      _ = Real.log 2 + (64 * n : ℝ) ^ η⁻¹ := by rw [radius, Real.log_exp]
  have hnk : (1:ℝ) ≤ (n:ℝ) ^ k := one_le_pow₀ hn1
  unfold bits
  rw [div_le_iff₀ hl2p]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hnk) hl2p.le,
    mul_nonneg (by positivity : (0:ℝ) ≤ 64 ^ k * (n:ℝ) ^ k) (by linarith : (0:ℝ) ≤ 2 * Real.log 2 - 1)]

theorem T_le_two_pow_iff {η : ℝ} (hη : 0 < η) {s : ℕ} (hs : 1 ≤ s) {R : ℝ} (hR : 0 ≤ R) :
    T η R ≤ 2 ^ (-(s : ℝ)) ↔ (2:ℝ) ^ ((s : ℝ) / η) ≤ Real.log R := by
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  rcases lt_or_ge R (Real.exp 1) with hlt | hge
  · rw [T_of_lt hη hR hlt]
    have h1 : (2:ℝ) ^ (-(s:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h2 : Real.log R < 1 := by
      rcases eq_or_lt_of_le hR with h0 | h0
      · rw [← h0, Real.log_zero]; norm_num
      · rw [← Real.log_exp 1]; exact Real.log_lt_log h0 hlt
    have h3 : (1:ℝ) ≤ 2 ^ ((s:ℝ) / η) := Real.one_le_rpow (by norm_num) (div_nonneg (by linarith) hη.le)
    constructor
    · intro h; linarith
    · intro h; linarith
  · have hl : 0 < Real.log R := Real.log_pos (lt_of_lt_of_le one_lt_e hge)
    rw [T_of_ge hη hge, Real.rpow_neg hl.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      inv_le_inv₀ (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos (by norm_num) _),
      div_eq_mul_inv, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (Real.rpow_inv_le_iff_of_pos (by positivity) hl.le hη).symm

theorem bits_ge {η : ℝ} (hη : 0 < η) {s : ℕ} (hs : 1 ≤ s) {R : ℝ} (hR : 0 ≤ R)
    (h : T η R ≤ 2 ^ (-(s : ℝ))) : (2:ℝ) ^ ((s : ℝ) / η) ≤ bits R := by
  have h1 := (T_le_two_pow_iff hη hs hR).1 h
  have hpos : 0 < (2:ℝ) ^ ((s : ℝ) / η) := Real.rpow_pos_of_pos (by norm_num) _
  have hlR : 0 < Real.log R := lt_of_lt_of_le hpos h1
  have hR0 : 0 < R := by
    rcases eq_or_lt_of_le hR with h0 | h0
    · rw [← h0, Real.log_zero] at hlR; exact absurd hlR (lt_irrefl 0)
    · exact h0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hmono : Real.log R ≤ Real.log (1 + R) := Real.log_le_log hR0 (by linarith)
  unfold bits
  rw [le_div_iff₀ hl2]
  nlinarith [mul_le_mul_of_nonneg_left hl21 hpos.le]

theorem admissible {η : ℝ} (hη : 0 < η) : Admissible (law η) (density η) where
  prob := isProbability hη
  measurable := (profile_measurable η).comp continuous_norm.measurable
  nonneg := fun _ => profile_nonneg hη _
  bounded := ⟨η, fun _ => profile_le hη _⟩
  radial := fun z w h => by simp only [density, h]
  density := rfl
  tail := tail_law hη

end MostLikelyDelaunay.HeavyTailsLog
