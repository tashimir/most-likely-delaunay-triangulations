-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.Truncation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

open MeasureTheory Filter Topology

namespace MostLikelyDelaunay.TailScales

open Truncation

theorem projected_tail {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (u radius : Ω → ℝ) (hu : Measurable u) (hd : ∀ z, |u z| ≤ radius z) (R : ℝ) :
    (ρ.map u).real {x | R < |x|} ≤ ρ.real {z | R < radius z} := by
  rw [map_measureReal_apply hu (measurableSet_lt measurable_const continuous_abs.measurable)]
  exact measureReal_mono (fun z hz => lt_of_lt_of_le hz (hd z)) (measure_ne_top _ _)

theorem split (μ : Measure ℝ) [IsProbabilityMeasure μ] {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    mean μ t ≤ t*R + μ.real {x | R < |x|} := by
  let E : Set ℝ := {x | R < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  have hi := (integrable_const (1:ℝ) (μ := μ)).indicator hE
  have hm := integral_mono (integrable_clip μ ht) ((integrable_const (t*R)).add hi) (fun x => by
    change clip t x ≤ t*R + E.indicator (fun _ => (1:ℝ)) x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      linarith [clip_le_one t x, mul_nonneg ht hR]
    · rw [Set.indicator_of_notMem hx, add_zero]
      change ¬ R < |x| at hx
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hx) ht))
  have hmass : (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real E := integral_indicator_one hE
  simpa only [mean, Pi.add_apply, integral_add, integrable_const, hi, hmass,
    integral_const, probReal_univ, one_smul, E] using hm

theorem dyadic_split (μ : Measure ℝ) [IsProbabilityMeasure μ] {C γ : ℝ}
    (tail : ∀ s : ℕ, 1 ≤ s → μ.real {x | (2:ℝ)^s < |x|} ≤ C / (s:ℝ)^γ)
    (j : ℕ) (hj : 3 ≤ j) :
    mean μ ((1/2:ℝ)^j) ≤ (2:ℝ)^(-(j:ℝ)/2) + C / ((j/2:ℕ):ℝ)^γ := by
  let R := (2:ℝ)^((j:ℝ)/2)
  have ht : 0 ≤ (1/2:ℝ)^j := by positivity
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hjd : 1 ≤ j/2 := by omega
  have thr : (2:ℝ)^(j/2) ≤ R := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : j/2*2 ≤ j := Nat.div_mul_le_self ..
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2 (by exact_mod_cast h)
  have cmp : μ.real {x | R < |x|} ≤ μ.real {x | (2:ℝ)^(j/2) < |x|} :=
    measureReal_mono (fun _ hx => thr.trans_lt hx)
  have hproduct : (1/2:ℝ)^j * R = (2:ℝ)^(-(j:ℝ)/2) := by
    have hpow : (1/2:ℝ)^j = (2:ℝ)^(-(j:ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [hpow, show R = (2:ℝ)^((j:ℝ)/2) from rfl, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  exact (split μ ht hr).trans (add_le_add hproduct.le (cmp.trans (tail _ hjd)))

private theorem scaled_exponential_bounded (γ : ℝ) (hγ : 0 < γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (j:ℝ)^γ * (2:ℝ)^(-(j:ℝ)/2) ≤ B := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ (Real.log 2 / 2)
    (by positivity)).comp tendsto_natCast_atTop_atTop
  have ev : ∀ᶠ j : ℕ in atTop, (j:ℝ)^γ * Real.exp (-(Real.log 2 / 2)*(j:ℝ)) < 1 :=
    hlim.eventually_lt_const (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨max 1 ((N:ℝ)^γ), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro j
  by_cases hj : N ≤ j
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    have h := hN j hj
    rw [show Real.log 2 * (-(j:ℝ)/2) = -(Real.log 2/2)*(j:ℝ) by ring]
    exact h.le.trans (le_max_left ..)
  · have h₁ : (2:ℝ)^(-(j:ℝ)/2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) (by norm_num))
    exact (mul_le_of_le_one_right (by positivity) h₁).trans
      ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast (le_of_not_ge hj)) hγ.le).trans (le_max_right ..))

theorem dyadic_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] {C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (tail : ∀ s : ℕ, 1 ≤ s → μ.real {x | (2:ℝ)^s < |x|} ≤ C / (s:ℝ)^γ) :
    ∃ A : ℕ, 0 < A ∧ ∀ j : ℕ, 3 ≤ j → mean μ ((1/2:ℝ)^j) ≤ (A:ℝ) / (j:ℝ)^γ := by
  obtain ⟨B,hB,e⟩ := scaled_exponential_bounded γ hγ
  obtain ⟨A,hA⟩ := exists_nat_gt (B + C*3^γ)
  have hconst : 0 < B + C*(3:ℝ)^γ := by positivity
  refine ⟨A, by exact_mod_cast hconst.trans hA, ?_⟩
  intro j hj
  have hp : 0 < (j:ℝ)^γ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < j by omega)) _
  have hf : 0 < ((j/2:ℕ):ℝ)^γ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < j/2 by omega)) _
  have hfloor : (j:ℝ)^γ ≤ (3:ℝ)^γ * ((j/2:ℕ):ℝ)^γ := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show j ≤ 3*(j/2) by omega)) hγ.le
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ ((2:ℝ)^(-(j:ℝ)/2) + C / ((j/2:ℕ):ℝ)^γ) * (j:ℝ)^γ :=
      mul_le_mul_of_nonneg_right (dyadic_split μ tail j hj) hp.le
    _ = (j:ℝ)^γ * (2:ℝ)^(-(j:ℝ)/2) + C*((j:ℝ)^γ / ((j/2:ℕ):ℝ)^γ) := by ring
    _ ≤ B + C*3^γ := add_le_add (e j) (mul_le_mul_of_nonneg_left ((div_le_iff₀ hf).2 hfloor) hC)
    _ ≤ _ := hA.le

noncomputable def cutoff (A : ℕ) (γ z : ℝ) : ℕ := max 3 ⌈((A:ℝ)/z)^γ⁻¹⌉₊

theorem cutoff_le_iff (A : ℕ) {γ z : ℝ} (hγ : 0 < γ) (hz : 0 < z) {j : ℕ} :
    cutoff A γ z ≤ j ↔ 3 ≤ j ∧ (A:ℝ) / (j:ℝ)^γ ≤ z := by
  rw [cutoff, max_le_iff, Nat.ceil_le]
  by_cases h : 3 ≤ j
  · have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hjp := Real.rpow_pos_of_pos hj γ
    constructor <;> rintro ⟨hh, hx⟩ <;> refine ⟨hh,?_⟩
    · have hh' := Real.rpow_le_rpow (by positivity) hx hγ.le
      rw [Real.rpow_inv_rpow (by positivity) hγ.ne'] at hh'
      exact (div_le_iff₀ hjp).2 (by nlinarith only [(div_le_iff₀ hz).1 hh'])
    · apply (Real.rpow_le_rpow_iff (by positivity) hj.le hγ).1
      rw [Real.rpow_inv_rpow (by positivity) hγ.ne']
      exact (div_le_iff₀ hz).2 (by nlinarith only [(div_le_iff₀ hjp).1 hx])
  · simp [h]

theorem cutoff_spec (A : ℕ) {γ z : ℝ} (hγ : 0 < γ) (hz : 0 < z) :
    3 ≤ cutoff A γ z ∧ (A:ℝ) / (cutoff A γ z:ℝ)^γ ≤ z :=
  (cutoff_le_iff A hγ hz).1 le_rfl

theorem integer_test (A j p q u v : ℕ) (hj : 0 < j) (hq : 0 < q) (hv : 0 < v) :
    (A:ℝ)/(j:ℝ)^((p:ℝ)/q) ≤ (u:ℝ)/v ↔
      (A*v)^q ≤ u^q * j^p := by
  have hjR : 0 < (j:ℝ) := by exact_mod_cast hj
  have hjP := Real.rpow_pos_of_pos hjR ((p:ℝ)/q)
  have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
  have he : ((j:ℝ)^((p:ℝ)/q))^q = (j:ℝ)^p := by
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hjR.le,
      div_mul_cancel₀ _ (by exact_mod_cast hq.ne'), Real.rpow_natCast]
  rw [div_le_div_iff₀ hjP hvR, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hq.ne',
    mul_pow (u:ℝ), he]
  exact_mod_cast Iff.rfl

private theorem clog_dilation (m : ℕ) : 2^Nat.clog 2 (m+1) ≤ 2*(m+1) := by
  generalize h : Nat.clog 2 (m+1) = n
  cases n with
  | zero => simp; omega
  | succ n =>
    have step : n < Nat.clog 2 (m+1) := by omega
    have hpow := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 step
    rw [pow_succ]
    omega

theorem polynomial_cutoff (A K m : ℕ) {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    let ℓ := Nat.clog 2 (m+1)
    (cutoff A γ (c*(1/2:ℝ)^(K*ℓ)/2):ℝ) ≤
      4 + (2*(A:ℝ)/c)^γ⁻¹ * (2*((m:ℝ)+1))^((K:ℝ)/γ) := by
  let ℓ := Nat.clog 2 (m+1)
  let z := c*(1/2:ℝ)^(K*ℓ)/2
  change (cutoff A γ z:ℝ) ≤ _
  have hz : 0 < z := by dsimp [z]; positivity
  have hbase : (A:ℝ)/z = (2*(A:ℝ)/c)*((2:ℝ)^ℓ)^K := by
    have h : (2:ℝ)^(K*ℓ) = ((2:ℝ)^ℓ)^K := by rw [mul_comm K ℓ, pow_mul]
    dsimp [z]
    rw [one_div, inv_pow, h]
    field_simp
  have bd : ((A:ℝ)/z)^γ⁻¹ ≤ (2*(A:ℝ)/c)^γ⁻¹ * (2*((m:ℝ)+1))^((K:ℝ)/γ) := by
    rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast _ K, ← Real.rpow_mul (by positivity), ← div_eq_mul_inv]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast clog_dilation m) (by positivity)
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ ((A:ℝ)/z)^γ⁻¹ by positivity)
  rw [cutoff, Nat.cast_max, Nat.cast_ofNat]
  apply max_le
  · linarith [show 0 ≤ ((A:ℝ)/z)^γ⁻¹ by positivity]
  · linarith

theorem polynomial_margin (K m : ℕ) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    d*c/8 * (1/(2*((m:ℝ)+1))^(2*K)) ≤
      d*c*((1/2:ℝ)^(K*Nat.clog 2 (m+1)))^2/8 := by
  let ℓ := Nat.clog 2 (m+1)
  have hb : (2:ℝ)^ℓ ≤ 2*((m:ℝ)+1) := by exact_mod_cast clog_dilation m
  have hp := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^ℓ by positivity) hb (2*K)
  have hinv := one_div_le_one_div_of_le (show 0 < ((2:ℝ)^ℓ)^(2*K) by positivity) hp
  have hid : ((1/2:ℝ)^(K*ℓ))^2 = 1 / ((2:ℝ)^ℓ)^(2*K) := by
    rw [one_div,inv_pow,inv_pow,one_div,← pow_mul,← pow_mul]
    congr 2
    ring
  change _ ≤ d*c*((1/2:ℝ)^(K*ℓ))^2/8
  rw [hid]
  exact (mul_le_mul_of_nonneg_left hinv (show 0 ≤ d*c/8 by positivity)).trans_eq (by ring)

end MostLikelyDelaunay.TailScales
