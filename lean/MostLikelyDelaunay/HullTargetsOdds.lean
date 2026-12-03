-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTargetsMass
import MostLikelyDelaunay.HullCalibration

namespace MostLikelyDelaunay.HullTargetsOdds

open TaylorBounds HullTargetsPoly HullCalibration

def expQ (D : ℕ) (x : ℚ) : ℚ := evQ (expSeries D) x

theorem expQ_cast (D : ℕ) (x : ℚ) : (expQ D x : ℝ) = partialExp D x := by
  rw [expQ, evQ_cast, ev_expSeries]

def openingQ (Bq ℓ : ℚ) (T a q : ℕ) : ℚ :=
  let w := ℓ * a / (Bq + ℓ * T)
  let r := expQ (q+1) (-w)
  dyadic (r / (1 + r)) (q+2)

private theorem exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ y - x := by
  have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  have h5 : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [h1, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h5 h4.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h5)]

theorem exp_neg_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (show (0:ℝ) ≤ y - x by linarith)]
    exact exp_neg_le hx h
  · rw [abs_sub_comm (Real.exp (-x)), abs_of_nonneg (show (0:ℝ) ≤ x - y by linarith)]
    exact exp_neg_le hy h

theorem odds_lipschitz {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r/(1+r) - s/(1+s)| ≤ |r - s| := by
  have e : r/(1+r) - s/(1+s) = (r - s)/((1+r)*(1+s)) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (show (0:ℝ) < (1+r)*(1+s) by positivity)]
  exact div_le_self (abs_nonneg _) (by nlinarith)

theorem opening_range {I : Type*} (a : I → ℕ) (i : I) {B ℓ : ℝ} {T : ℕ}
    (hB : 7/8 ≤ B) (hℓ : 0 ≤ ℓ) (hT : 0 ≤ ℓ * T) (ha : ℓ * a i ≤ 1/8) :
    6/13 ≤ opening (B + ℓ*T)⁻¹ ℓ a i ∧ opening (B + ℓ*T)⁻¹ ℓ a i ≤ 1/2 := by
  have A0 : 0 ≤ ℓ * a i := mul_nonneg hℓ (Nat.cast_nonneg _)
  have den : 7/8 ≤ B + ℓ*T := by linarith
  have w0 : 0 ≤ (B + ℓ*T)⁻¹ * (ℓ * a i) := mul_nonneg (inv_nonneg.mpr (by linarith)) A0
  have w7 : (B + ℓ*T)⁻¹ * (ℓ * a i) ≤ 1/7 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    nlinarith
  unfold opening
  simp only [neg_mul]
  set r := Real.exp (-((B + ℓ*T)⁻¹ * (ℓ * a i)))
  have r1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have r0 : 6/7 ≤ r := by linarith [Real.add_one_le_exp (-((B + ℓ*T)⁻¹ * (ℓ * a i)))]
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

theorem openingQ_error {I : Type*} (a : I → ℕ) (i : I) {B : ℝ} {Bq ℓ : ℚ} {T q : ℕ}
    (hB : 7/8 ≤ B) (hBq : |(Bq:ℝ) - B| ≤ 1/2^(q+2))
    (hℓ : 0 ≤ ℓ) (ha : (ℓ:ℝ) * a i ≤ 1/8) :
    |(openingQ Bq ℓ T (a i) q : ℝ) - opening (B + ℓ*T)⁻¹ ℓ a i| ≤ 1/2^q := by
  set L : ℝ := (ℓ:ℝ) with hL
  have L0 : 0 ≤ L := by rw [hL]; exact_mod_cast hℓ
  set A : ℝ := (a i : ℝ) with hA
  have A0 : 0 ≤ A := Nat.cast_nonneg _
  have LA0 : 0 ≤ L * A := mul_nonneg L0 A0
  have LT0 : 0 ≤ L * T := mul_nonneg L0 (Nat.cast_nonneg _)
  have small : (1:ℝ)/2^(q+2) ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^(q+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have Bqb := abs_le.mp hBq
  have dB : 7/8 ≤ B + L*T := by linarith
  have dBq : 5/8 ≤ (Bq:ℝ) + L*T := by linarith
  set w : ℝ := (B + L*T)⁻¹ * (L * A) with hw
  set wt : ℝ := L * A / ((Bq:ℝ) + L*T) with hwt
  have w0 : 0 ≤ w := mul_nonneg (inv_nonneg.mpr (by linarith)) LA0
  have wt0 : 0 ≤ wt := div_nonneg LA0 (by linarith)
  have wt5 : wt ≤ 1/2 := by
    rw [hwt, div_le_iff₀ (by linarith)]
    nlinarith
  have dw : |wt - w| ≤ |(Bq:ℝ) - B| := by
    have e : wt - w = L*A*(B - Bq)/(((Bq:ℝ) + L*T)*(B + L*T)) := by
      rw [hwt, hw]
      field_simp
      ring
    have den : (0:ℝ) < ((Bq:ℝ) + L*T)*(B + L*T) := mul_pos (by linarith) (by linarith)
    rw [e, abs_div, abs_mul, abs_of_nonneg LA0, abs_of_pos den, abs_sub_comm B,
      div_le_iff₀ den]
    have prod := mul_le_mul dBq dB (by norm_num) (by linarith)
    have big : L * A ≤ ((Bq:ℝ) + L*T)*(B + L*T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right big (abs_nonneg ((Bq:ℝ) - B))]

  set r : ℝ := partialExp (q+1) (-wt) with hr
  have taylor : |Real.exp (-wt) - r| ≤ 1/2^(q+2) := by
    have h := negative_error (q+1) wt wt0
    refine h.trans ?_
    have f1 : (1:ℝ) ≤ ((q+1+1).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have p1 : wt^(q+1+1) ≤ (1/2)^(q+1+1) := pow_le_pow_left₀ wt0 wt5 _
    calc wt^(q+1+1) / ((q+1+1).factorial : ℝ) ≤ wt^(q+1+1) := div_le_self (by positivity) f1
      _ ≤ (1/2)^(q+1+1) := p1
      _ = 1/2^(q+2) := by rw [one_div_pow]
  have eb : 1/2 ≤ Real.exp (-wt) := by linarith [Real.add_one_le_exp (-wt)]
  have r0 : 0 ≤ r := by linarith [(abs_le.mp taylor).2]
  have castR : ((expQ (q+1) (-(ℓ * (a i:ℚ) / (Bq + ℓ * T))) : ℚ) : ℝ) = r := by
    rw [expQ_cast, hr, hwt, hL, hA]
    push_cast
    ring_nf
  have castV : ((let w := ℓ * (a i:ℚ) / (Bq + ℓ * T)
      let r := expQ (q+1) (-w)
      r / (1 + r) : ℚ) : ℝ) = r / (1 + r) := by
    simp only
    push_cast
    rw [castR]
  have round := dyadic_error_real
    (let w := ℓ * (a i:ℚ) / (Bq + ℓ * T)
     let r := expQ (q+1) (-w)
     r / (1 + r)) (q+2)
  rw [castV] at round
  have openEq : opening (B + L*T)⁻¹ L a i = Real.exp (-w) / (1 + Real.exp (-w)) := by
    unfold opening
    simp only [neg_mul]
    rfl
  have s1 : |r/(1+r) - Real.exp (-wt)/(1 + Real.exp (-wt))| ≤ 1/2^(q+2) := by
    refine (odds_lipschitz r0 (Real.exp_pos _).le).trans ?_
    rw [abs_sub_comm]
    exact taylor
  have s2 : |Real.exp (-wt)/(1 + Real.exp (-wt)) - Real.exp (-w)/(1 + Real.exp (-w))| ≤
      1/2^(q+2) := by
    refine (odds_lipschitz (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    refine (exp_neg_lipschitz wt0 w0).trans ?_
    exact dw.trans hBq
  change |((dyadic (let w := ℓ * (a i:ℚ) / (Bq + ℓ * T)
      let r := expQ (q+1) (-w)
      r / (1 + r)) (q+2) : ℚ) : ℝ) - opening (B + L*T)⁻¹ L a i| ≤ 1/2^q
  rw [openEq]
  have t1 := abs_sub_le ((dyadic (let w := ℓ * (a i:ℚ) / (Bq + ℓ * T)
      let r := expQ (q+1) (-w)
      r / (1 + r)) (q+2) : ℚ) : ℝ) (r/(1+r)) (Real.exp (-w) / (1 + Real.exp (-w)))
  have t2 := abs_sub_le (r/(1+r)) (Real.exp (-wt)/(1 + Real.exp (-wt)))
    (Real.exp (-w) / (1 + Real.exp (-w)))
  have e : (1:ℝ)/2^(q+2) + 1/2^(q+2) + 1/2^(q+2) ≤ 1/2^q := by
    rw [pow_add]
    have : (0:ℝ) < 2^q := by positivity
    field_simp
    norm_num
  linarith

theorem openingQ_bits {I : Type*} (a : I → ℕ) (i : I) {B : ℝ} {Bq ℓ : ℚ} {T q : ℕ}
    (hB : 7/8 ≤ B) (hBq : |(Bq:ℝ) - B| ≤ 1/2^(q+2))
    (hℓ : 0 ≤ ℓ) (ha : (ℓ:ℝ) * a i ≤ 1/8) :
    RationalClearanceBits.bounded (openingQ Bq ℓ T (a i) q) (2*q+5) := by
  set wq : ℚ := ℓ * (a i:ℚ) / (Bq + ℓ * T) with hwq
  have small : (1:ℝ)/2^(q+2) ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^(q+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have Bqb := abs_le.mp hBq
  have L0 : (0:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have LT0 : (0:ℝ) ≤ ℓ * T := mul_nonneg L0 (Nat.cast_nonneg _)
  have LA0 : (0:ℝ) ≤ ℓ * a i := mul_nonneg L0 (Nat.cast_nonneg _)
  have wR : (wq : ℝ) = (ℓ:ℝ) * a i / ((Bq:ℝ) + ℓ * T) := by rw [hwq]; push_cast; ring
  have w0 : (0:ℝ) ≤ wq := by rw [wR]; exact div_nonneg LA0 (by linarith)
  have w5 : (wq:ℝ) ≤ 1/2 := by
    rw [wR, div_le_iff₀ (by linarith)]
    nlinarith
  have taylor := negative_error (q+1) (wq:ℝ) w0
  have p1 : (wq:ℝ)^(q+1+1) ≤ 1 := pow_le_one₀ w0 (by linarith)
  have f1 : (1:ℝ) ≤ ((q+1+1).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  have tb : (wq:ℝ)^(q+1+1) / ((q+1+1).factorial : ℝ) ≤ 1/2 := by
    have := (div_le_self (by positivity) f1).trans
      (pow_le_pow_left₀ w0 w5 (q+1+1) |>.trans_eq (one_div_pow (2:ℝ) (q+1+1)))
    refine this.trans ?_
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^(q+1+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have eb : 1/2 ≤ Real.exp (-(wq:ℝ)) := by linarith [Real.add_one_le_exp (-(wq:ℝ))]
  have rR : ((expQ (q+1) (-wq) : ℚ) : ℝ) = partialExp (q+1) (-(wq:ℝ)) := by
    rw [expQ_cast]
    push_cast
    rfl
  have r0 : (0:ℝ) ≤ expQ (q+1) (-wq) := by
    rw [rR]
    linarith [(abs_le.mp (taylor.trans tb)).2]
  have r0q : (0:ℚ) ≤ expQ (q+1) (-wq) := by exact_mod_cast r0
  have hx : |expQ (q+1) (-wq) / (1 + expQ (q+1) (-wq))| ≤ 2^0 := by
    rw [pow_zero, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have h := dyadic_bits hx (q+2)
  rw [show 2*(q+2)+0+1 = 2*q+5 by ring] at h
  exact h

end MostLikelyDelaunay.HullTargetsOdds
