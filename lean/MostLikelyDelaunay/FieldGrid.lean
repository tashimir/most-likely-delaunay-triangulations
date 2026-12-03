-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.BiasCalibration

open MeasureTheory

namespace MostLikelyDelaunay.FieldGrid

open CellTests BiasCalibration LocalDensityResponse FieldResponse

def field (q : ℚ) (k : ℕ) : ℚ := q * (5/4)^k

private theorem succ_cast (q : ℚ) (k : ℕ) :
    (field q (k+1) : ℝ) = 5*(field q k : ℝ)/4 := by
  push_cast [field, pow_succ]
  ring

theorem exists_calibrated {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : LinearCycle ι) (d : ι) {J r G : ℝ} (H : Window (zeroLaw μ g d) J r G)
    {q : ℚ} (hq : 0 ≤ q) {w : ℝ} (hw : 0 < w)
    (hstart : 2*G*(q : ℝ) < 7/5*w)
    (hsmall : 7/5*w ≤ 11*J/6 * min (4*r/5) (1/4))
    (K : ℕ) (hK : (1/4 : ℝ) ≤ (field q K : ℝ)) :
    ∃ k ≤ K, 0 < k ∧
      (∀ i < k, bias μ g d (field q i) < 7/5*w) ∧
      7/5*w ≤ bias μ g d (field q k) ∧
      bias μ g d (field q k) < 21/10*w ∧ bias μ g d (field q k) < 13/5*w := by
  classical
  let _ := atomless H
  have hmono := bias_monotone μ g d
  have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have hzero : bias μ g d 0 = 0 := by
    have h := bias_odd μ hsym g d 0
    rw [neg_zero] at h
    linarith
  have hqsmall : bias μ g d (field q 0) < 7/5*w := by
    have h := bias_lipschitz μ g d H (q : ℝ) 0
    rw [hzero, sub_zero, sub_zero, abs_of_nonneg hqR] at h
    simpa [field] using ((le_abs_self _).trans h).trans_lt hstart
  let z := min (4*r/5) (1/4)
  have hz : 0 ≤ z := le_min (by linarith [H.radius_pos]) (by norm_num)
  have hθ : 7/5*w ≤ bias μ g d z := hsmall.trans
    (near_bounds μ hsym g d H hz ((min_le_left _ _).trans (by linarith [H.radius_pos]))).1
  have hfinal : 7/5*w ≤ bias μ g d (field q K) :=
    hθ.trans (hmono ((min_le_right _ _).trans hK))
  have hex : ∃ k : ℕ, 7/5*w ≤ bias μ g d (field q k) := ⟨K,hfinal⟩
  let k := Nat.find hex
  have htop : k ≤ K := Nat.find_min' hex hfinal
  have hlow : 7/5*w ≤ bias μ g d (field q k) := Nat.find_spec hex
  have hprior : ∀ i < k, bias μ g d (field q i) < 7/5*w :=
    fun i hi => lt_of_not_ge (Nat.find_min hex hi)
  obtain ⟨i, heq⟩ : ∃ i : ℕ, k = i+1 := by
    cases hk : k with
    | zero => rw [hk] at hlow; exact False.elim (not_lt_of_ge hlow hqsmall)
    | succ i => exact ⟨i,rfl⟩
  have hprev := hprior i (by omega)
  have hz' : (field q i : ℝ) ≤ 4*r/5 := by
    have hlt : (field q i : ℝ) < z := lt_of_not_ge (fun hh => (not_le_of_gt hprev) (hθ.trans (hmono hh)))
    exact hlt.le.trans (min_le_left _ _)
  have hfield : 0 ≤ (field q i : ℝ) := by
    unfold field
    push_cast
    positivity
  have hratio := ratio μ hsym g d H hfield hz'
  rw [← succ_cast, ← heq] at hratio
  exact ⟨k,htop,by omega,hprior,hlow,by linarith,by linarith⟩

def dyadicStart (s : ℕ) : ℚ := (1/2)^s

theorem exists_dyadic_stop (s : ℕ) (hs : 2 ≤ s) :
    ∃ K ≤ 4*s, (1/4 : ℚ) ≤ field (dyadicStart s) K ∧
      (∀ i < K, field (dyadicStart s) i < 1/4) ∧
      ∀ i ≤ K, field (dyadicStart s) i < 5/16 := by
  classical
  have hlast : (1/4 : ℚ) ≤ field (dyadicStart s) (4*s) := by
    simp only [field, dyadicStart, pow_mul, ← mul_pow]
    have h : (1:ℚ) ≤ (1/2)*((5/4)^4) := by norm_num
    exact (by norm_num : (1/4 : ℚ) ≤ 1).trans (one_le_pow₀ h)
  have hex : ∃ k : ℕ, (1/4 : ℚ) ≤ field (dyadicStart s) k := ⟨_,hlast⟩
  let K := Nat.find hex
  have hK : K ≤ 4*s := Nat.find_min' hex hlast
  have hprior : ∀ i < K, field (dyadicStart s) i < 1/4 :=
    fun i hi => lt_of_not_ge (Nat.find_min hex hi)
  refine ⟨K, hK, Nat.find_spec hex, hprior, ?_⟩
  intro i hi
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact (hprior i hlt).trans (by norm_num)
  · cases h : K with
    | zero =>
      simp only [field, pow_zero, mul_one, dyadicStart]
      have hh := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num : (1/2:ℚ) ≤ 1) hs
      exact hh.trans_lt (by norm_num)
    | succ i =>
      have hh := hprior i (by omega)
      unfold field at hh ⊢
      rw [pow_succ, ← mul_assoc]
      linarith

theorem dyadic_certificate (s k : ℕ) :
    field (dyadicStart s) k = (5:ℚ)^k / 2^(s+2*k) ∧ (5:ℕ)^k ≤ 2^(3*k) := by
  constructor
  · simp [field, dyadicStart, div_pow, pow_add, pow_mul]
    ring
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) k

end MostLikelyDelaunay.FieldGrid
