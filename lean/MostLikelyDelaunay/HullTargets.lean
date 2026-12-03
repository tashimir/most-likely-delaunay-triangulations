-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTargetsShift

namespace MostLikelyDelaunay.HullTargets

open NormalCDF HullCalibration HullTargetsSection HullTargetsMass
open HullTargetsOdds HullTargetsShift RationalClearanceBits

def probe (m q : ℕ) : ℚ := probeMassQ m (q+3)

def odds (m q : ℕ) (ℓ : ℚ) (T a : ℕ) : ℚ := openingQ (probe m q) ℓ T a (q+1)

def shift (m q : ℕ) (ℓ : ℚ) (T a : ℕ) : ℚ := shiftQ (odds m q ℓ T a) (q+1)

theorem targets {m : ℕ} (hm : 0 < m) {I : Type*} (a : I → ℕ) (i : I) {ℓ : ℚ} {T q : ℕ}
    (hq : 4 ≤ q) (hℓ : 0 ≤ ℓ) (ha : (ℓ:ℝ) * a i ≤ 1/8) :
    |(probe m q : ℝ) - probeMass m| ≤ 1/2^(q+3) ∧ bounded (probe m q) (2*q+10) ∧
    |(odds m q ℓ T (a i) : ℝ) - opening (probeMass m + ℓ*T)⁻¹ ℓ a i| ≤ 1/2^(q+1) ∧
    bounded (odds m q ℓ T (a i)) (2*q+7) ∧
    |(shift m q ℓ T (a i) : ℝ)| ≤ 1/4 ∧
    |phi (shift m q ℓ T (a i)) - opening (probeMass m + ℓ*T)⁻¹ ℓ a i| ≤ 1/2^q ∧
    bounded (shift m q ℓ T (a i)) (2*q+8) := by
  have hB := probeMass_bounds hm
  have e1 : |(probe m q : ℝ) - probeMass m| ≤ 1/2^(q+1+2) := probeMassQ_error hm (q+3)
  have b1 : bounded (probe m q) (2*q+10) := by
    have h := probeMassQ_bits hm (q+3)
    rw [show 2*(q+3)+4 = 2*q+10 by ring] at h
    exact h
  have e2 : |(odds m q ℓ T (a i) : ℝ) - opening (probeMass m + ℓ*T)⁻¹ ℓ a i| ≤ 1/2^(q+1) :=
    openingQ_error (T := T) a i hB.1 e1 hℓ ha
  have b2 : bounded (odds m q ℓ T (a i)) (2*q+7) := by
    have h := openingQ_bits (T := T) a i hB.1 e1 hℓ ha
    rw [show 2*(q+1)+5 = 2*q+7 by ring] at h
    exact h
  have L0 : (0:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have rng := opening_range a i hB.1 L0 (mul_nonneg L0 (Nat.cast_nonneg T)) ha
  have small : (1:ℝ)/2^(q+1) ≤ 1/32 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (32:ℝ) = 2^5 := by norm_num
      _ ≤ 2^(q+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e2' := abs_le.mp e2
  have lo : (161/384 : ℚ) ≤ odds m q ℓ T (a i) := by
    have h : ((161/384 : ℚ) : ℝ) ≤ (odds m q ℓ T (a i) : ℝ) := by
      push_cast
      linarith [rng.1]
    exact (Rat.cast_le (K := ℝ)).mp h
  have hi : odds m q ℓ T (a i) ≤ 223/384 := by
    have h : (odds m q ℓ T (a i) : ℝ) ≤ ((223/384 : ℚ) : ℝ) := by
      push_cast
      linarith [rng.2]
    exact (Rat.cast_le (K := ℝ)).mp h
  obtain ⟨s1, s2, s3⟩ := shiftQ_spec lo hi (q+1)
  refine ⟨e1.trans_eq (by ring_nf), b1, e2, b2, s1, ?_, ?_⟩
  · have t := abs_sub_le (phi (shift m q ℓ T (a i))) (odds m q ℓ T (a i) : ℝ)
      (opening (probeMass m + ℓ*T)⁻¹ ℓ a i)
    have e : (1:ℝ)/2^(q+1) + 1/2^(q+1) = 1/2^q := by rw [pow_succ]; ring
    unfold shift at t ⊢
    linarith
  · have h := s3
    rw [show 2*(q+1)+6 = 2*q+8 by ring] at h
    exact h

def shifts (a : List ℕ) (T q : ℕ) (ℓ : ℚ) : List ℚ :=
  (List.range a.length).map fun i => shift a.length q ℓ T (a.getD i 0)

theorem shifts_length (a : List ℕ) (T q : ℕ) (ℓ : ℚ) : (shifts a T q ℓ).length = a.length := by
  simp [shifts]

theorem shifts_getD (a : List ℕ) (T q : ℕ) (ℓ : ℚ) {i : ℕ} (hi : i < a.length) :
    (shifts a T q ℓ).getD i 0 = shift a.length q ℓ T (a.getD i 0) := by
  simp [shifts, hi]

theorem shifts_spec {a : List ℕ} (ha0 : 0 < a.length) {ℓ : ℚ} {T q : ℕ} (hq : 4 ≤ q)
    (hℓ : 0 ≤ ℓ) (small : ∀ i < a.length, (ℓ:ℝ) * a.getD i 0 ≤ 1/8) :
    (shifts a T q ℓ).length = a.length ∧
    |(probe a.length q : ℝ) - probeMass a.length| ≤ 1/2^q ∧
    bounded (probe a.length q) (2*q+10) ∧
    ∀ i (hi : i < a.length),
      |((shifts a T q ℓ).getD i 0 : ℝ)| ≤ 1/4 ∧
      |phi ((shifts a T q ℓ).getD i 0) - opening (probeMass a.length + ℓ*T)⁻¹ ℓ
        (fun j : Fin a.length => a.getD j 0) ⟨i, hi⟩| ≤ 1/2^q ∧
      bounded ((shifts a T q ℓ).getD i 0) (2*q+8) := by
  have t0 := targets ha0 (fun j : Fin a.length => a.getD j 0) ⟨0, ha0⟩ (T := T) hq hℓ (small 0 ha0)
  have p8 : (1:ℝ)/2^(q+3) ≤ 1/2^q :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨shifts_length a T q ℓ, t0.1.trans p8, t0.2.1, fun i hi => ?_⟩
  have t := targets ha0 (fun j : Fin a.length => a.getD j 0) ⟨i, hi⟩ (T := T) hq hℓ (small i hi)
  rw [shifts_getD a T q ℓ hi]
  exact ⟨t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩

end MostLikelyDelaunay.HullTargets
