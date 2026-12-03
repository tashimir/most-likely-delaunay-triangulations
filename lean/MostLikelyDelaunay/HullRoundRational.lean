-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullRadicals
import MostLikelyDelaunay.RationalClearanceBits

namespace MostLikelyDelaunay.HullRoundRational
open HullRadicals RationalClearance RationalClearanceBits

theorem scaled_normal_error {dx dy d R ε : ℝ} {n : ℕ} (hn : (n:ℝ) = dx^2+dy^2) (npos : 0 < n)
    (lo : 0 ≤ Real.sqrt n - R) (hi : Real.sqrt n - R ≤ ε) :
    (d*dy*(R/n) - d*(dy/Real.sqrt n))^2 + (-(d*dx*(R/n)) - d*(-(dx/Real.sqrt n)))^2 ≤
      (|d| *ε)^2 := by
  set s := Real.sqrt (n:ℝ) with hs
  have nR : (0:ℝ) < n := by exact_mod_cast npos
  have hn0 : (n:ℝ) ≠ 0 := nR.ne'
  have hs2 : s^2 = (n:ℝ) := Real.sq_sqrt nR.le
  have spos : 0 < s := Real.sqrt_pos.mpr nR
  have frac (z : ℝ) : z/s = z*s/n := by
    rw [← hs2, pow_two, mul_div_mul_right _ _ spos.ne']
  rw [frac dy, frac dx]
  have ident : (d*dy*(R/n) - d*(dy*s/n))^2 + (-(d*dx*(R/n)) - d*(-(dx*s/n)))^2 =
      (d*(R-s)/n)^2*(dx^2+dy^2) := by ring
  rw [ident, ← hn]
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast npos
  have E : (R - s)^2 ≤ ε^2 := by
    rw [show (R - s)^2 = (s - R)^2 by ring]
    exact pow_le_pow_left₀ lo hi 2
  calc (d*(R-s)/n)^2*n = d^2*(R-s)^2/n := by
        rw [div_pow, div_mul_eq_mul_div, pow_two (n:ℝ), mul_div_mul_right _ _ hn0, mul_pow]
    _ ≤ d^2*(R-s)^2 := div_le_self (by positivity) n1
    _ ≤ d^2*ε^2 := mul_le_mul_of_nonneg_left E (sq_nonneg _)
    _ = (|d| *ε)^2 := by rw [mul_pow, sq_abs]

theorem root_normal_error (dx dy d : ℝ) {n : ℕ} (hn : (n:ℝ) = dx^2+dy^2) (npos : 0 < n)
    (p : ℕ) :
    (d*dy*((rootApprox n p:ℝ)/n) - d*(dy/Real.sqrt n))^2 +
      (-(d*dx*((rootApprox n p:ℝ)/n)) - d*(-(dx/Real.sqrt n)))^2 ≤ (|d| *(1/2^p))^2 :=
  scaled_normal_error hn npos (root_error n p).1 (root_error n p).2

theorem widen {x : ℚ} {A B : ℕ} (h : bounded x A) (le : A ≤ B) : bounded x B :=
  h.trans (Nat.pow_le_pow_right (by decide) le)

theorem nat_fits {k B : ℕ} (le : k ≤ 2^B) : bounded (k:ℚ) B := by
  simpa only [bounded,height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_le_iff]
    using And.intro le (Nat.one_le_pow B 2 (by decide))

theorem int_fits (z : ℤ) {k : ℕ} (h : |z| ≤ (2:ℤ)^k) : bounded (z:ℚ) k := by
  have n : z.natAbs ≤ 2^k := by
    exact_mod_cast (show (z.natAbs:ℤ) ≤ (2:ℤ)^k by rwa [Int.natCast_natAbs])
  change max (z:ℚ).num.natAbs (z:ℚ).den ≤ 2^k
  simpa only [Rat.num_intCast,Rat.den_intCast,max_le_iff] using
    And.intro n (Nat.one_le_pow k 2 (by decide))

theorem neg_fits {x : ℚ} {A : ℕ} (h : bounded x A) : bounded (-x) A := by
  simpa only [bounded,height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using h

theorem root_bits {n B : ℕ} (hn : n ≤ 2^B) (p : ℕ) : bounded (rootApprox n p) (B+2*p+p) := by
  unfold rootApprox
  apply divide
  · apply nat_fits
    calc Nat.sqrt (n*(2^p)^2) ≤ n*(2^p)^2 := Nat.sqrt_le_self _
      _ ≤ 2^B*(2^p)^2 := Nat.mul_le_mul_right _ hn
      _ = 2^(B+2*p) := by ring
  · rw [show (2:ℚ)^p = ((2^p:ℕ):ℚ) by push_cast; rfl]
    exact nat_fits le_rfl

end MostLikelyDelaunay.HullRoundRational
