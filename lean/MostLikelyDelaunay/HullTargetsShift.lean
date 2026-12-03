-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTargetsOdds
import MostLikelyDelaunay.HullBisection
import MostLikelyDelaunay.NormalSampler

namespace MostLikelyDelaunay.HullTargetsShift

open NormalCDF NormalSampler RationalClearanceBits

def shiftedCdf (q : ℕ) (x : ℚ) : ℚ := evaluator (2^q) (x - 1/4)

def shiftQ (p : ℚ) (q : ℕ) : ℚ := HullBisection.scale (shiftedCdf q) p (1/2) q - 1/4

theorem area_quarter : 31/128 ≤ area (1/4) := by
  have h : (∫ t in (0:ℝ)..1/4, (31/32:ℝ)) ≤ ∫ t in (0:ℝ)..1/4, Real.exp (-(t^2)/2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) ..)
    intro t ht
    change 0 ≤ t ∧ t ≤ 1/4 at ht
    have s : t^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ ht.1 ht.2 2
    linarith [Real.add_one_le_exp (-(t^2)/2)]
  norm_num [intervalIntegral.integral_const] at h
  exact h

theorem cdf_quarter : 223/384 ≤ phi (1/4) ∧ phi (-(1/4)) ≤ 161/384 := by
  have a := area_quarter
  have ha := HullTargetsMass.alpha_bounds
  have f := integral_formula (1/4)
  have s := symmetry (1/4)
  have m := mul_le_mul ha.1 a (by norm_num) (by linarith [ha.1])
  constructor <;> linarith

theorem shiftQ_spec {p : ℚ} (lo : 161/384 ≤ p) (hi : p ≤ 223/384) (q : ℕ) :
    |(shiftQ p q : ℝ)| ≤ 1/4 ∧ |phi (shiftQ p q) - p| ≤ 1/2^q ∧
      bounded (shiftQ p q) (2*q+6) := by
  let f : ℚ → ℝ := fun x => phi ((x:ℝ) - 1/4)
  have S0 : (0:ℚ) < 1/2 := by norm_num
  have cq := cdf_quarter
  have approx : ∀ x : ℚ, 0 < x → x ≤ 1/2 →
      |f x - (shiftedCdf q x : ℝ)| ≤ 1/(16*((2^q : ℕ) : ℝ)) := by
    intro x x0 x1
    have hx : |((x - 1/4 : ℚ) : ℝ)| ≤ (NormalQuantiles.cutoff (2^q) : ℝ) := by
      have c2 : (2:ℝ) ≤ (NormalQuantiles.cutoff (2^q) : ℝ) := by
        unfold NormalQuantiles.cutoff
        push_cast
        linarith [(Nat.cast_nonneg (2^q).size : (0:ℝ) ≤ (2^q).size)]
      have xr0 : (0:ℝ) < x := by exact_mod_cast x0
      have xr1 : (x:ℝ) ≤ 1/2 := by
        have h := (Rat.cast_le (K := ℝ)).mpr x1
        push_cast at h
        exact h
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have h := evaluator_error (q := 2^q) (by positivity) (x - 1/4) hx
    rw [abs_sub_comm]
    have e : ((x - 1/4 : ℚ) : ℝ) = (x:ℝ) - 1/4 := by push_cast; ring
    rw [e] at h
    exact h
  have lo' : f 0 ≤ p := by
    have : f 0 = phi (-(1/4)) := by simp [f]
    rw [this]
    have : (161/384 : ℝ) ≤ p := by
      have h := (Rat.cast_le (K := ℝ)).mpr lo
      push_cast at h
      exact h
    linarith [cq.2]
  have hi' : (p:ℝ) ≤ f (1/2) := by
    have : f (1/2) = phi (1/4) := by simp only [f]; norm_num
    rw [this]
    have : (p:ℝ) ≤ 223/384 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hi
      push_cast at h
      exact h
    linarith [cq.1]
  have modulus : ∀ x y : ℚ, 0 ≤ x → x ≤ y → y ≤ 1/2 → f y - f x ≤ 1 * ((y:ℝ) - x) := by
    intro x y _ xy _
    have l := lipschitz ((y:ℝ) - 1/4) ((x:ℝ) - 1/4)
    have xy' : (x:ℝ) ≤ y := by exact_mod_cast xy
    rw [show (y:ℝ) - 1/4 - ((x:ℝ) - 1/4) = (y:ℝ) - x by ring,
      abs_of_nonneg (show (0:ℝ) ≤ (y:ℝ) - x by linarith)] at l
    simp only [f, one_mul]
    linarith [(abs_le.mp l).2]
  have err := HullBisection.error (shiftedCdf q) f p S0 (η := 1/(16*((2^q : ℕ) : ℝ)))
    (L := 1) (by positivity) approx lo' hi' modulus q
  have ins := HullBisection.scale_inside (shiftedCdf q) p S0 q
  set s := HullBisection.scale (shiftedCdf q) p (1/2) q with hs
  have sR0 : (0:ℝ) < s := by exact_mod_cast ins.1
  have sR1 : (s:ℝ) ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ins.2
    push_cast at h
    exact h
  have castS : ((shiftQ p q : ℚ) : ℝ) = (s:ℝ) - 1/4 := by
    rw [shiftQ, ← hs]
    push_cast
    try ring
  refine ⟨?_, ?_, ?_⟩
  · rw [castS, abs_le]
    constructor <;> linarith
  · rw [castS]
    refine err.trans ?_
    have e1 : (1:ℝ)/(16*((2^q : ℕ) : ℝ)) = (1/16) * (1/2^q) := by
      push_cast
      ring
    have e2 : 1 * ((1/2 : ℚ) : ℝ) / 2^(q+1) = (1/4) * (1/2^q) := by
      push_cast
      ring
    rw [e1, e2]
    have : (0:ℝ) ≤ 1/2^q := by positivity
    linarith
  · have half : bounded (1/2:ℚ) 1 := by
      unfold bounded RationalClearance.height
      decide +kernel
    have quarter : bounded (1/4:ℚ) 2 := by
      unfold bounded RationalClearance.height
      decide +kernel
    have b := HullBisection.scale_bits (shiftedCdf q) p (1/2) q 1 half
    have h := minus b quarter
    rw [show 1 + (q+1) + (q+1) + 2 + 1 = 2*q+6 by ring] at h
    rw [shiftQ, ← hs]
    exact h

end MostLikelyDelaunay.HullTargetsShift
