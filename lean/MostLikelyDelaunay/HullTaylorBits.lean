-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullIntegerPowers
import MostLikelyDelaunay.HullMomentBits

namespace MostLikelyDelaunay.HullTaylorBits
open HullIntegerPowers HullQuadraticMoments MvPolynomial

def coefficientBits (k b B : ℕ) := (k+1)+k*k+b*k+B*k

private theorem factorial_bound (k : ℕ) : k.factorial≤2^(k*k) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (show k<2^k from Nat.lt_two_pow_self).le k)

theorem denominator_bound {q b : ℕ} (hq : q≤2^b) (k : ℕ) :
    denominator q k≤2^(k*k+b*k) := by
  rw [pow_add,pow_mul 2 b]
  exact Nat.mul_le_mul (factorial_bound k) (Nat.pow_le_pow_left hq k)

theorem numerator_bound (a : ZPoly) {A B b q : ℕ} (ha : ∀f∈a.support,|a.coeff f|≤(A:ℤ))
    (seed : a.support.card*A≤2^B) (hq : 0<q) (qb : q≤2^b) (k : ℕ) (e : Index) :
    |(numerator a q k).coeff e|≤(2:ℤ)^coefficientBits k b B := by
  have fac := factorial_bound k
  have maxterm (i : ℕ) (hi : i∈Finset.range (k+1)) :
      |((((k.factorial/i.factorial)*q^(k-i):ℕ):ℤ)*(a^i).coeff e)|≤
        (2:ℤ)^(k*k+b*k+B*k) := by
    have le : i≤k := by simpa using hi
    have w : k.factorial/i.factorial*q^(k-i)≤2^(k*k+b*k) := by
      rw [pow_add,pow_mul 2 b]
      exact Nat.mul_le_mul ((Nat.div_le_self ..).trans fac)
        ((Nat.pow_le_pow_right hq (Nat.sub_le ..)).trans (Nat.pow_le_pow_left qb k))
    have p:=power_coeff a ha i e
    have w2 : (a.support.card*A)^i≤2^(B*k) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left seed i).trans (Nat.pow_le_pow_right (by positivity) le)
    have w3 : |(a^i).coeff e|≤(2:ℤ)^(B*k) := p.trans (by exact_mod_cast w2)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(((k.factorial/i.factorial)*q^(k-i):ℕ):ℤ)),pow_add]
    exact mul_le_mul (by exact_mod_cast w) w3 (abs_nonneg _) (by positivity)
  rw [coeff_numerator]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑ _i∈Finset.range (k+1),(2:ℤ)^(k*k+b*k+B*k) := Finset.sum_le_sum maxterm
    _= ((k+1:ℕ):ℤ)*2^(k*k+b*k+B*k) := by simp
    _≤ (2:ℤ)^(k+1)*2^(k*k+b*k+B*k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k+1<2^(k+1) from Nat.lt_two_pow_self).le) (by positivity)
    _=_ := by rw [←pow_add];congr 1;unfold coefficientBits;omega

end MostLikelyDelaunay.HullTaylorBits
