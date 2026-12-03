-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.InsertionBox

namespace MostLikelyDelaunay.GridEncoding

def numerator (a d : ℤ) (b e k i : ℕ) : ℤ := a*e*(k+1) + d*b*(i+1)
def denominator (b e k : ℕ) := b*e*(k+1)

theorem represents (a d : ℤ) {b e : ℕ} (hb : 0<b) (he : 0<e) (k i : ℕ) :
    0 < denominator b e k ∧
    InsertionBox.coord ((a:ℚ)/b) ((d:ℚ)/e) k i =
      (numerator a d b e k i : ℚ)/(denominator b e k : ℚ) := by
  constructor
  · unfold denominator; positivity
  · simpa [numerator,denominator] using InsertionBox.coord_fraction a d b e k i hb he

theorem magnitude (a d : ℤ) (b e k i H : ℕ)
    (ha : a.natAbs ≤ H) (hd : d.natAbs ≤ H) (hb : b ≤ H) (he : e ≤ H) (hi : i ≤ k) :
    (numerator a d b e k i).natAbs ≤ 2*H^2*(k+1) ∧ denominator b e k ≤ H^2*(k+1) := by
  have left := Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul ha he)
  have right := Nat.mul_le_mul (Nat.mul_le_mul hd hb) (Nat.add_le_add_right hi 1)
  constructor
  · unfold numerator
    apply (Int.natAbs_add_le ..).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    change a.natAbs*e*(k+1) + d.natAbs*b*(i+1) ≤ _
    exact (Nat.add_le_add left right).trans_eq (by ring)
  · simpa [denominator,pow_two] using Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul hb he)

theorem binary_budget (a d : ℤ) (b e k i B K : ℕ)
    (ha : a.natAbs ≤ 2^B) (hd : d.natAbs ≤ 2^B) (hb : b ≤ 2^B) (he : e ≤ 2^B)
    (hi : i ≤ k) (hk : k+1 ≤ 2^K) :
    (numerator a d b e k i).natAbs < 2^(2*B+K+2) ∧ denominator b e k < 2^(2*B+K+2) := by
  obtain ⟨top,bot⟩ := magnitude a d b e k i (2^B) ha hd hb he hi
  have idpow : (2^B : ℕ)^2*2^K = 2^(2*B+K) := by rw [← pow_mul,← pow_add,Nat.mul_comm B 2]
  have all : (2^B : ℕ)^2*(k+1) ≤ 2^(2*B+K) :=
    (Nat.mul_le_mul_left _ hk).trans_eq idpow
  have positive : 0 < (2:ℕ)^(2*B+K) := by positivity
  rw [Nat.mul_assoc] at top
  constructor <;> rw [pow_add,show (2:ℕ)^2=4 by decide] <;> omega

end MostLikelyDelaunay.GridEncoding
