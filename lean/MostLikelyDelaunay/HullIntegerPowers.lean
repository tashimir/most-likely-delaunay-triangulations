-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullEdgePolynomial
set_option maxHeartbeats 600000

namespace MostLikelyDelaunay.HullIntegerPowers
open HullQuadraticMoments MvPolynomial
abbrev ZPoly := MvPolynomial (Fin 5) ℤ
noncomputable section

theorem row_eq (a z : ZPoly) (e : Index) :
    (z*a).coeff e=∑ f ∈ a.support, if f≤e then z.coeff (e-f)*a.coeff f else 0 := by
  conv_lhs => rw [a.as_sum]
  simp only [Finset.mul_sum,coeff_sum,coeff_mul_monomial']

theorem update_le (a z : ZPoly) (e : Index) {A Z : ℕ}
    (ha : ∀f∈a.support,|(a.coeff f)|≤(A:ℤ)) (hz : ∀f,|(z.coeff f)|≤(Z:ℤ)) :
    |(z*a).coeff e|≤((a.support.card*A*Z:ℕ):ℤ) := by
  rw [row_eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _f ∈ a.support, (Z:ℤ)*A := by
      apply Finset.sum_le_sum
      intro f hf
      split_ifs
      · rw [abs_mul];gcongr;exacts [hz _,ha _ hf]
      · rw [abs_zero];positivity
    _ = _ := by simp;ring

theorem power_coeff (a : ZPoly) {A : ℕ} (ha : ∀f∈a.support,|a.coeff f|≤(A:ℤ))
    (k : ℕ) (e : Index) : |(a^k).coeff e|≤((a.support.card*A:ℕ):ℤ)^k := by
  induction k generalizing e with
  | zero=>simp only [pow_zero,coeff_one];split_ifs <;> norm_num
  | succ k ih=>
    rw [pow_succ]
    have row := update_le a (a^k) e ha (Z:=(a.support.card*A)^k)
      (by intro f;exact_mod_cast ih f)
    simpa only [Nat.cast_mul,Nat.cast_pow,pow_succ,mul_comm] using row

def numerator (a : ZPoly) (q k : ℕ) : ZPoly :=
  ∑ i∈Finset.range (k+1),C (((k.factorial/i.factorial)*q^(k-i):ℕ):ℤ)*a^i

def denominator (q k : ℕ) := k.factorial*q^k

theorem coeff_numerator (a : ZPoly) (q k : ℕ) (e : Index) :
    (numerator a q k).coeff e=∑ i∈Finset.range (k+1),
      (((k.factorial/i.factorial)*q^(k-i):ℕ):ℤ)*(a^i).coeff e := by
  simp only [numerator,coeff_sum,coeff_C_mul]

theorem numerator_correct (a : ZPoly) {q : ℕ} (hq : 0<q) (k : ℕ) :
    map (Int.castRingHom ℚ) (numerator a q k) =
    C (denominator q k:ℚ)*HullEdgePolynomial.taylor
      (C ((q:ℚ)⁻¹)*map (Int.castRingHom ℚ) a) k := by
  simp only [numerator,HullEdgePolynomial.taylor,Finset.mul_sum,map_sum,map_mul,map_C,map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i≤k := by simpa using hi
  have eq : (k.factorial/i.factorial:ℕ)*i.factorial=k.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial le)
  have pq : (q:ℚ)^(k-i)*(q:ℚ)^i=(q:ℚ)^k := by rw [←pow_add,Nat.sub_add_cancel le]
  have qi : (q:ℚ)≠0 := by positivity
  have fi : (i.factorial:ℚ)≠0 := by positivity
  have coef : ((((k.factorial/i.factorial)*q^(k-i):ℕ):ℤ):ℚ)=
      (denominator q k:ℚ)*(i.factorial:ℚ)⁻¹*((q:ℚ)⁻¹)^i := by
    have fac : ((k.factorial/i.factorial:ℕ):ℚ)*(i.factorial:ℚ)=(k.factorial:ℚ) := by exact_mod_cast eq
    unfold denominator
    rw [Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow]
    rw [inv_pow]
    field_simp
    linear_combination (q:ℚ)^k*fac+((k.factorial/i.factorial:ℕ):ℚ)*(i.factorial:ℚ)*pq
  rw [mul_pow,←C_pow]
  change C _ * _=C _ * (C _ * (C _ * _))
  simp only [←mul_assoc,←C_mul]
  rw [←coef];rfl

end
end MostLikelyDelaunay.HullIntegerPowers
