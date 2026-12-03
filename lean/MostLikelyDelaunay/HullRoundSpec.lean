-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullSpec
import MostLikelyDelaunay.HullRoundRational
import MostLikelyDelaunay.HullBridge

namespace MostLikelyDelaunay.HullRoundSpec
open IncirclePolynomial HullGeometry HullSupport HullEdgePolynomial
open HullRadicals HullBridge HullSpec HullRoundRational
open RationalClearance RationalClearanceBits

private theorem edge_dx (m i : ℕ) : (edgeQ m i 0).dx = ((20:ℤ):ℚ) := by
  simp only [edgeQ, lowerQ]; push_cast; ring

private theorem edge_dy (m i : ℕ) : (edgeQ m i 0).dy = ((20*(2*(i:ℤ)+1-m):ℤ):ℚ) := by
  simp only [edgeQ, lowerQ]; push_cast; ring

private theorem real_dx (m i : ℕ) : ((edgeQ m i 0).dx:ℝ) = (lower m (i+1)).1-(lower m i).1 := by
  rw [edge_dx]; simp only [lower]; push_cast; ring

private theorem real_dy (m i : ℕ) : ((edgeQ m i 0).dy:ℝ) = (lower m (i+1)).2-(lower m i).2 := by
  rw [edge_dy]; simp only [lower]; push_cast; ring

private theorem sq_cast (m i : ℕ) :
    (edgeSq m i:ℝ) = ((edgeQ m i 0).dx:ℝ)^2+((edgeQ m i 0).dy:ℝ)^2 := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (edgeSq_eq m i 0)
  simp only [D, Rat.cast_add, Rat.cast_pow, Rat.cast_natCast] at h
  exact h.symm

private theorem sq_pos (m i : ℕ) : 0 < edgeSq m i := by
  unfold edgeSq; positivity

theorem normalR_eq_outward (m i : ℕ) : normalR m i = outward m i := by
  have hl : Real.sqrt (edgeSq m i) = len (lower m i) (lower m (i+1)) := by
    unfold len; rw [sq_cast, real_dx, real_dy]
  unfold normalR outward unitNormal
  rw [hl, real_dx, real_dy]

theorem round_error (m i : ℕ) (d : ℚ) (p : ℕ) :
    (((roundNormal m i d p).1:ℝ)-d*(normalR m i).1)^2+
      (((roundNormal m i d p).2:ℝ)-d*(normalR m i).2)^2 ≤ (|(d:ℝ)| *(1/2^p))^2 := by
  have h := root_normal_error ((edgeQ m i 0).dx:ℝ) ((edgeQ m i 0).dy:ℝ) (d:ℝ) (sq_cast m i)
    (sq_pos m i) p
  simpa only [roundNormal, normalR, Rat.cast_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast]
    using h

theorem centre_error (m i : ℕ) (d s : ℚ) (p : ℕ) :
    ((castP (candidateCentre m i d s p)).1-(middle m i+((s:ℝ)*d)•normalR m i).1)^2+
      ((castP (candidateCentre m i d s p)).2-(middle m i+((s:ℝ)*d)•normalR m i).2)^2 ≤
      ((s:ℝ)*(|(d:ℝ)| *(1/2^p)))^2 := by
  have e := round_error m i d p
  have m1 : ((middleQ m i).1:ℝ) = (middle m i).1 := congrArg Prod.fst (middle_cast m i)
  have m2 : ((middleQ m i).2:ℝ) = (middle m i).2 := congrArg Prod.snd (middle_cast m i)
  have k1 : (castP (candidateCentre m i d s p)).1-(middle m i+((s:ℝ)*d)•normalR m i).1 =
      (s:ℝ)*(((roundNormal m i d p).1:ℝ)-d*(normalR m i).1) := by
    simp only [castP, candidateCentre, Rat.cast_add, Rat.cast_mul, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, m1]
    ring
  have k2 : (castP (candidateCentre m i d s p)).2-(middle m i+((s:ℝ)*d)•normalR m i).2 =
      (s:ℝ)*(((roundNormal m i d p).2:ℝ)-d*(normalR m i).2) := by
    simp only [castP, candidateCentre, Rat.cast_add, Rat.cast_mul, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul, m2]
    ring
  rw [k1, k2]
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (s:ℝ))]

private theorem prec (U m A : ℕ) :
    1/(2:ℝ)^HullItemScale.precision U m A ≤ HullItemScale.beta U m A := by
  let N := 2*m+4
  have np : 0<(N:ℝ) := by dsimp [N]; positivity
  have nbits : (N:ℝ)≤(2:ℝ)^N.size := by exact_mod_cast (Nat.lt_size_self N).le
  change 1/(2:ℝ)^(m+2*HullScaleBudget.k U m A+16+2*N.size) ≤
    1/((2:ℝ)^m*((2:ℝ)^HullScaleBudget.k U m A)^2*2^16*(N:ℝ)^2)
  apply one_div_le_one_div_of_le (by positivity)
  rw [show 2*HullScaleBudget.k U m A=HullScaleBudget.k U m A*2 by omega,
    show 2*N.size=N.size*2 by omega]
  simp only [pow_add,pow_mul]
  gcongr

theorem instance_rounding (I : HullInstance) (A i : ℕ)
    (hc : I.centre i = candidateCentre I.m i (I.shift i) (I.scale i) (I.q+I.N))
    (hq : I.q = HullItemScale.precision I.U I.m A) (hb : I.beta = betaQ I.U I.m A)
    (hd : |(I.shift i:ℝ)| ≤ 1/4) (hs : 0 ≤ I.scale i) :
    ((castP (I.centre i)).1-(I.idealCentre i).1)^2+
      ((castP (I.centre i)).2-(I.idealCentre i).2)^2 ≤ ((I.scale i:ℝ)*I.beta/I.N)^2 := by
  have e := centre_error I.m i (I.shift i) (I.scale i) (I.q+I.N)
  rw [← hc] at e
  refine e.trans ?_
  have sR : (0:ℝ) ≤ I.scale i := by exact_mod_cast hs
  have Np : (0:ℝ) < I.N := by unfold HullInstance.N; positivity
  have h2 : 1/(2:ℝ)^I.q ≤ (I.beta:ℝ) := by
    rw [hq, hb, betaQ_cast]; exact prec I.U I.m A
  have b0 : (0:ℝ) ≤ I.beta := le_trans (by positivity) h2
  have hN : 1/(2:ℝ)^I.N ≤ 1/(I.N:ℝ) :=
    one_div_le_one_div_of_le Np (by exact_mod_cast (Nat.lt_two_pow_self (n := I.N)).le)
  have key : |(I.shift i:ℝ)| *(1/2^(I.q+I.N)) ≤ (I.beta:ℝ)/I.N := by
    calc |(I.shift i:ℝ)| *(1/2^(I.q+I.N)) = |(I.shift i:ℝ)| *((1/2^I.q)*(1/2^I.N)) := by
          rw [pow_add, one_div_mul_one_div]
      _ ≤ 1*((I.beta:ℝ)*(1/(I.N:ℝ))) :=
          mul_le_mul (by linarith) (mul_le_mul h2 hN (by positivity) b0) (by positivity)
            zero_le_one
      _ = (I.beta:ℝ)/I.N := by ring
  have lhs0 : 0 ≤ (I.scale i:ℝ)*(|(I.shift i:ℝ)| *(1/2^(I.q+I.N))) := by positivity
  calc ((I.scale i:ℝ)*(|(I.shift i:ℝ)| *(1/2^(I.q+I.N))))^2 ≤ ((I.scale i:ℝ)*((I.beta:ℝ)/I.N))^2 :=
        pow_le_pow_left₀ lhs0 (mul_le_mul_of_nonneg_left key sR) 2
    _ = ((I.scale i:ℝ)*I.beta/I.N)^2 := by rw [mul_div_assoc]

theorem preparation_centre (probeOf : List ℕ → ℕ → ℚ) (shiftsOf : List ℕ → ℕ → List ℚ)
    (a : List ℕ) (T i : ℕ) (hi : i < a.length) :
    let I := HullPreparation probeOf shiftsOf a T
    I.centre i = candidateCentre I.m i (I.shift i) (I.scale i) (I.q+I.N) := by
  intro I
  simp [I, HullPreparation, HullInstance.centre, HullInstance.shift, HullInstance.scale,
    HullInstance.N, hi]

theorem preparation_rounding (probeOf : List ℕ → ℕ → ℚ) (shiftsOf : List ℕ → ℕ → List ℚ)
    (a : List ℕ) (T i : ℕ) (hi : i < a.length) :
    let I := HullPreparation probeOf shiftsOf a T
    |(I.shift i:ℝ)| ≤ 1/4 → 0 ≤ I.scale i →
    ((castP (I.centre i)).1-(I.idealCentre i).1)^2+
      ((castP (I.centre i)).2-(I.idealCentre i).2)^2 ≤ ((I.scale i:ℝ)*I.beta/I.N)^2 := by
  intro I hd hs
  exact instance_rounding I a.sum i (preparation_centre probeOf shiftsOf a T i hi) rfl rfl hd hs

theorem rounding_close (I : HullInstance) (i : ℕ)
    (h : ((castP (I.centre i)).1-(I.idealCentre i).1)^2+
      ((castP (I.centre i)).2-(I.idealCentre i).2)^2 ≤ ((I.scale i:ℝ)*I.beta/I.N)^2) :
    ((castP (I.centre i)).1-(middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).1)^2+
      ((castP (I.centre i)).2-(middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).2)^2 ≤
      ((I.scale i:ℝ)*((I.beta:ℝ)/I.N))^2 := by
  rw [← normalR_eq_outward, ← mul_div_assoc]
  exact h

private theorem sigma_bound (m i : ℕ) (hi : i < m) : |2*(i:ℤ)+1-m| ≤ m := by
  rw [abs_le]; constructor <;> omega

theorem round_bits (m i : ℕ) (hi : i < m) (d : ℚ) (p : ℕ) {A : ℕ} (hd : bounded d A) :
    bounded (roundNormal m i d p).1 (A+5*m+3*p+25) ∧
      bounded (roundNormal m i d p).2 (A+5*m+3*p+25) := by
  have hm : m < 2^m := Nat.lt_two_pow_self
  have hs := sigma_bound m i hi
  have hdx : bounded (edgeQ m i 0).dx 5 := by
    rw [edge_dx]; exact int_fits 20 (by norm_num)
  have hdy : bounded (edgeQ m i 0).dy (m+5) := by
    rw [edge_dy]
    apply int_fits
    have hm' : (m:ℤ) ≤ 2^m := by exact_mod_cast hm.le
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℤ) < 20), pow_add]
    nlinarith [abs_nonneg (2*(i:ℤ)+1-m)]
  have hn : edgeSq m i ≤ 2^(2*m+10) := by
    unfold edgeSq
    have ha : ((2*i+1:ℤ)-m).natAbs ≤ m := by
      have : ((((2*i+1:ℤ)-m).natAbs:ℕ):ℤ) ≤ m := by rw [Int.natCast_natAbs]; exact hs
      exact_mod_cast this
    have h2 : ((2*i+1:ℤ)-m).natAbs^2 ≤ m^2 := Nat.pow_le_pow_left ha 2
    have h3 : m^2 ≤ 2^(2*m) := by
      calc m^2 ≤ (2^m)^2 := Nat.pow_le_pow_left hm.le 2
        _ = 2^(2*m) := by rw [← pow_mul, mul_comm]
    have h4 : 1 ≤ 2^(2*m) := Nat.one_le_two_pow
    calc 400+400*((2*i+1:ℤ)-m).natAbs^2 ≤ 1024*2^(2*m) := by linarith
      _ = 2^(2*m+10) := by rw [pow_add]; ring
  have hrn := divide (root_bits hn p) (nat_fits hn)
  have h1 := times_bound (times_bound hd hdy) hrn
  have h2 := neg_fits (times_bound (times_bound hd hdx) hrn)
  exact ⟨widen h1 (by omega), widen h2 (by omega)⟩

end MostLikelyDelaunay.HullRoundSpec
