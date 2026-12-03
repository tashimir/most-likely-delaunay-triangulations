-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.HullTargetsGrid
import MostLikelyDelaunay.HullTargetsMass

namespace MostLikelyDelaunay.HullTargetsSizes

open HullTargetsPoly HullTargetsGrid HullTargetsMass RationalClearanceBits

attribute [local irreducible] gaussPoly areaPoly stripPoly

def kernelMag (D : ℕ) : ℚ := (5/2)^(D+1)

def gaussDen (D : ℕ) : ℕ := D.factorial * 2^(D+1)

def compMag (m D : ℕ) : ℚ := kernelMag D * (80*(m:ℚ)^2 + 1)^(3*D+5)

def topMag (m D : ℕ) : ℚ := (3*D+5) * kernelMag D * (10*(m:ℚ)^2)^(3*D+5)

def stripMag (m D : ℕ) : ℚ := (3*D+4) * (kernelMag D * (topMag m D + compMag m D))

def stripDen (D : ℕ) : ℕ := gaussDen D * areaDen D * (9*D+15).factorial

def valueMag (m D : ℕ) : ℚ := 2 * ((9*D+16) * stripMag m D * (10*(m:ℚ))^(9*D+16))

theorem cutSlope_fine {m i : ℕ} (hi : i < m) : Fine 1 (40*(m:ℚ)^2) (cutSlope m i) := by
  have h1 : (i:ℚ) + 1 ≤ m := by exact_mod_cast hi
  have h0 : (0:ℚ) ≤ i := Nat.cast_nonneg i
  refine ⟨⟨2*i+1-m, by unfold cutSlope; push_cast; ring⟩, ?_⟩
  unfold cutSlope
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (show (0:ℚ) ≤ m by linarith) (show (0:ℚ) ≤ m - 1 by linarith)]

theorem cutIntercept_fine {m i : ℕ} (hi : i < m) : Fine 1 (40*(m:ℚ)^2) (cutIntercept m i) := by
  have h1 : (i:ℚ) + 1 ≤ m := by exact_mod_cast hi
  have h0 : (0:ℚ) ≤ i := Nat.cast_nonneg i
  refine ⟨⟨(2*i+1-m)*(10*m) - 20*i*(i+1) - 10*m^2, by unfold cutIntercept cutSlope; push_cast; ring⟩, ?_⟩
  unfold cutIntercept cutSlope
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h0 (show (0:ℚ) ≤ m - i - 1 by linarith),
    sq_nonneg (2*(i:ℚ) - m), mul_nonneg (show (0:ℚ) ≤ m by linarith) (show (0:ℚ) ≤ m - 1 by linarith)]

theorem affine_grid {m i : ℕ} (hi : i < m) :
    Grid 1 (40*(m:ℚ)^2) [cutIntercept m i, cutSlope m i] := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact cutIntercept_fine hi
  · exact cutSlope_fine hi

theorem strip_grid {m i : ℕ} (hi : i < m) (D : ℕ) :
    Grid (gaussDen D * areaDen D) (stripMag m D) (stripPoly m D i) ∧
      (stripPoly m D i).length ≤ 9*D+15 := by
  have hm : (1:ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨gG, lG⟩ := gaussPoly_grid D
  obtain ⟨gA, lA⟩ := areaPoly_grid D
  have k0 : (0:ℚ) ≤ kernelMag D := by unfold kernelMag; positivity
  have S0 : (0:ℚ) ≤ 40*(m:ℚ)^2 := by positivity
  have gC := grid_comp (by positivity) S0 (affine_grid hi) gA
  have len2 : ([cutIntercept m i, cutSlope m i].length : ℚ) = 2 := by simp
  rw [len2] at gC
  have base : (2:ℚ) * (40*(m:ℚ)^2) + 1 = 80*(m:ℚ)^2 + 1 := by ring
  rw [base] at gC
  have gC' : Grid (areaDen D) (compMag m D) (comp (areaPoly D) [cutIntercept m i, cutSlope m i]) := by
    refine gC.mono (by simp) ?_
    unfold compMag kernelMag
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith [sq_nonneg (m:ℚ)]) lA)
      (by positivity)
  have hx : ((10*(m:ℤ)^2 : ℤ) : ℚ) = 10*(m:ℚ)^2 := by push_cast; ring
  have top := areaPoly_value D (x := 10*(m:ℤ)^2) (X := 10*(m:ℚ)^2) (by nlinarith)
    (by rw [hx, abs_of_nonneg (by positivity)])
  rw [hx] at top
  have t0 : (0:ℚ) ≤ topMag m D := by unfold topMag kernelMag; positivity
  have c0 : (0:ℚ) ≤ compMag m D := by unfold compMag kernelMag; positivity
  have h1 : Grid (areaDen D) (topMag m D) [evQ (areaPoly D) (10*(m:ℚ)^2)] := by
    rw [grid_cons]
    exact ⟨top, grid_nil _ _⟩
  have neg : Fine 1 1 (-1 : ℚ) := ⟨⟨-1, by norm_num⟩, by norm_num⟩
  have h2 := grid_scale neg gC'
  rw [one_mul, one_mul] at h2
  have gV := grid_add t0 c0 h1 h2
  constructor
  · unfold stripPoly
    have g := grid_mul k0 (add_nonneg t0 c0) gV gG
    refine g.mono dvd_rfl ?_
    unfold stripMag
    have lG' : ((gaussPoly D).length : ℚ) ≤ 3*D+4 := by exact_mod_cast lG
    exact mul_le_mul_of_nonneg_right lG' (mul_nonneg k0 (add_nonneg t0 c0))
  · unfold stripPoly
    have l1 := length_mul (gaussPoly D)
      (add [evQ (areaPoly D) (10*(m:ℚ)^2)] (scale (-1) (comp (areaPoly D) [cutIntercept m i, cutSlope m i])))
    have l2 : (comp (areaPoly D) [cutIntercept m i, cutSlope m i]).length ≤
        (areaPoly D).length * 2 + 1 := by
      simpa using length_comp (areaPoly D) [cutIntercept m i, cutSlope m i]
    rw [length_add, length_scale] at l1
    simp only [List.length_cons, List.length_nil] at l1
    have : (areaPoly D).length * 2 ≤ (3*D+5) * 2 := Nat.mul_le_mul_right 2 lA
    omega

theorem stripValue_fine {m i : ℕ} (hi : i < m) (D : ℕ) :
    Fine (stripDen D) (valueMag m D) (stripValue m D i) := by
  have hm : (1:ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h1 : (i:ℚ) + 1 ≤ m := by exact_mod_cast hi
  have h0 : (0:ℚ) ≤ i := Nat.cast_nonneg i
  obtain ⟨gP, lP⟩ := strip_grid hi D
  have s0 : (0:ℚ) ≤ stripMag m D := by
    unfold stripMag topMag compMag kernelMag
    positivity
  have gA := grid_anti s0 gP
  have gA' : Grid (stripDen D) (stripMag m D) (anti (stripPoly m D i)) :=
    gA.mono (Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial lP)) le_rfl
  have lA : (anti (stripPoly m D i)).length ≤ 9*D+16 := by rw [length_anti]; omega
  have X1 : (1:ℚ) ≤ 10*(m:ℚ) := by linarith
  have val : ∀ x : ℤ, |(x:ℚ)| ≤ 10*(m:ℚ) →
      Fine (stripDen D) ((9*D+16) * stripMag m D * (10*(m:ℚ))^(9*D+16))
        (evQ (anti (stripPoly m D i)) x) := by
    intro x hx
    have f := fine_evQ s0 X1 hx gA'
    refine f.mono dvd_rfl ?_
    have lA' : ((anti (stripPoly m D i)).length : ℚ) ≤ 9*D+16 := by exact_mod_cast lA
    exact mul_le_mul (mul_le_mul_of_nonneg_right lA' s0) (pow_le_pow_right₀ X1 lA)
      (by positivity) (mul_nonneg (by positivity) s0)
  have ea : ((20*(i:ℤ) - 10*m : ℤ) : ℚ) = 20*(i:ℚ) - 10*m := by push_cast; ring
  have eb : ((20*(i:ℤ) - 10*m + 20 : ℤ) : ℚ) = 20*(i:ℚ) - 10*m + 20 := by push_cast; ring
  have fa := val (20*(i:ℤ) - 10*m) (by rw [ea, abs_le]; constructor <;> linarith)
  have fb := val (20*(i:ℤ) - 10*m + 20) (by rw [eb, abs_le]; constructor <;> linarith)
  rw [ea] at fa
  rw [eb] at fb
  unfold stripValue integral
  refine (fb.sub fa).mono dvd_rfl (le_of_eq ?_)
  unfold valueMag
  ring

theorem massSum_fine {m : ℕ} (D : ℕ) :
    Fine (stripDen D) (m * valueMag m D) (massSum m D) := by
  unfold massSum
  exact fine_sum (fun i => stripValue m D i) m (fun i hi => stripValue_fine hi D)

theorem normalizerArg_fine (D K : ℕ) (hK : 1 ≤ K) :
    Fine (areaDen D) ((3*D+5) * kernelMag D * (K:ℚ)^(3*D+5)) (evQ (areaPoly D) K) := by
  have K1 : (1:ℚ) ≤ K := by exact_mod_cast hK
  have h := areaPoly_value D (x := (K:ℤ)) (X := (K:ℚ)) K1 (by simp)
  push_cast at h
  exact h

def gaussDenBits (D : ℕ) : ℕ := D*D + (D+1)

def areaDenBits (D : ℕ) : ℕ := gaussDenBits D + (3*D+4)*(3*D+4)

def stripDenBits (D : ℕ) : ℕ := gaussDenBits D + areaDenBits D + (9*D+15)*(9*D+15)

def kernelBits (D : ℕ) : ℕ := 2*(D+1)

def sumBits (m D : ℕ) : ℕ := (3*D+5) + kernelBits D + (2*m+7)*(3*D+5) + 1

def stripBits (m D : ℕ) : ℕ := (3*D+4) + (kernelBits D + sumBits m D)

def valueBits (m D : ℕ) : ℕ := 1 + (((9*D+16) + stripBits m D) + (m+4)*(9*D+16))

private theorem fact_le (n : ℕ) : n.factorial ≤ 2^(n*n) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n)

theorem gaussDen_le (D : ℕ) : gaussDen D ≤ 2^(gaussDenBits D) := by
  unfold gaussDen gaussDenBits
  calc D.factorial * 2^(D+1) ≤ 2^(D*D) * 2^(D+1) := Nat.mul_le_mul (fact_le D) le_rfl
    _ = 2^(D*D + (D+1)) := (pow_add 2 (D*D) (D+1)).symm

theorem areaDen_le (D : ℕ) : areaDen D ≤ 2^(areaDenBits D) := by
  unfold areaDen areaDenBits
  calc D.factorial * 2^(D+1) * (3*D+4).factorial ≤ 2^(gaussDenBits D) * 2^((3*D+4)*(3*D+4)) :=
        Nat.mul_le_mul (gaussDen_le D) (fact_le _)
    _ = 2^(gaussDenBits D + (3*D+4)*(3*D+4)) := (pow_add _ _ _).symm

theorem stripDen_le (D : ℕ) : stripDen D ≤ 2^(stripDenBits D) := by
  unfold stripDen stripDenBits
  calc gaussDen D * areaDen D * (9*D+15).factorial ≤
        2^(gaussDenBits D) * 2^(areaDenBits D) * 2^((9*D+15)*(9*D+15)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (gaussDen_le D) (areaDen_le D)) (fact_le _)
    _ = 2^(gaussDenBits D + areaDenBits D + (9*D+15)*(9*D+15)) := by rw [← pow_add, ← pow_add]

private theorem mul2 {x y : ℚ} {a b : ℕ} (_hx0 : 0 ≤ x) (hx : x ≤ 2^a) (hy0 : 0 ≤ y) (hy : y ≤ 2^b) :
    x * y ≤ 2^(a+b) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy0 (by positivity)

private theorem pow2 {x : ℚ} {a : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ 2^a) (n : ℕ) : x^n ≤ 2^(a*n) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ hx0 hx n

private theorem nat2 (n : ℕ) : (n:ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self).le

private theorem mono2 {x : ℚ} {a b : ℕ} (hx : x ≤ 2^a) (h : a ≤ b) : x ≤ 2^b :=
  hx.trans (pow_le_pow_right₀ (by norm_num) h)

theorem kernelMag_le (D : ℕ) : kernelMag D ≤ 2^(kernelBits D) := by
  have h : (5/2:ℚ)^(D+1) ≤ 4^(D+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) (D+1)
  have e : (4:ℚ)^(D+1) = 2^(kernelBits D) := by
    unfold kernelBits
    rw [pow_mul]
    norm_num
  unfold kernelMag
  rw [← e]
  exact h

theorem kernelMag_nonneg (D : ℕ) : 0 ≤ kernelMag D := by unfold kernelMag; positivity

theorem compMag_nonneg (m D : ℕ) : 0 ≤ compMag m D :=
  mul_nonneg (kernelMag_nonneg D) (by positivity)

theorem topMag_nonneg (m D : ℕ) : 0 ≤ topMag m D :=
  mul_nonneg (mul_nonneg (by positivity) (kernelMag_nonneg D)) (by positivity)

theorem stripMag_nonneg (m D : ℕ) : 0 ≤ stripMag m D :=
  mul_nonneg (by positivity) (mul_nonneg (kernelMag_nonneg D)
    (add_nonneg (topMag_nonneg m D) (compMag_nonneg m D)))

theorem valueMag_nonneg (m D : ℕ) : 0 ≤ valueMag m D :=
  mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (stripMag_nonneg m D))
    (by positivity))

private theorem sq_le (m : ℕ) : (m:ℚ)^2 ≤ 2^(2*m) := by
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg m) (nat2 m) 2

theorem compMag_le (m D : ℕ) : compMag m D ≤ 2^(kernelBits D + (2*m+7)*(3*D+5)) := by
  have b : 80*(m:ℚ)^2 + 1 ≤ 2^(2*m+7) := by
    have s := sq_le m
    have p : (1:ℚ) ≤ 2^(2*m) := one_le_pow₀ (by norm_num)
    rw [pow_add]
    nlinarith
  exact mul2 (kernelMag_nonneg D) (kernelMag_le D) (by positivity) (pow2 (by positivity) b _)

theorem topMag_le (m D : ℕ) :
    topMag m D ≤ 2^((3*D+5) + kernelBits D + (2*m+4)*(3*D+5)) := by
  have b : 10*(m:ℚ)^2 ≤ 2^(2*m+4) := by
    have s := sq_le m
    rw [pow_add]
    nlinarith
  have n := nat2 (3*D+5)
  push_cast at n
  unfold topMag
  exact mul2 (mul_nonneg (by positivity) (kernelMag_nonneg D))
    (mul2 (by positivity) n (kernelMag_nonneg D) (kernelMag_le D))
    (by positivity) (pow2 (by positivity) b _)

theorem sum_le (m D : ℕ) : topMag m D + compMag m D ≤ 2^(sumBits m D) := by
  have t := mono2 (topMag_le m D) (show (3*D+5) + kernelBits D + (2*m+4)*(3*D+5) ≤
    (3*D+5) + kernelBits D + (2*m+7)*(3*D+5) by nlinarith)
  have c := mono2 (compMag_le m D) (show kernelBits D + (2*m+7)*(3*D+5) ≤
    (3*D+5) + kernelBits D + (2*m+7)*(3*D+5) by nlinarith)
  unfold sumBits
  rw [pow_succ]
  linarith

theorem stripMag_le (m D : ℕ) : stripMag m D ≤ 2^(stripBits m D) := by
  have n := nat2 (3*D+4)
  push_cast at n
  unfold stripMag stripBits
  exact mul2 (by positivity) n
    (mul_nonneg (kernelMag_nonneg D) (add_nonneg (topMag_nonneg m D) (compMag_nonneg m D)))
    (mul2 (kernelMag_nonneg D) (kernelMag_le D)
      (add_nonneg (topMag_nonneg m D) (compMag_nonneg m D)) (sum_le m D))

private theorem ten_le (m : ℕ) : 10*(m:ℚ) ≤ 2^(m+4) := by
  have s := nat2 m
  have m0 : (0:ℚ) ≤ m := Nat.cast_nonneg m
  have e : (2:ℚ)^(m+4) = 2^m * 16 := by rw [pow_add]; norm_num
  rw [e]
  linarith

private theorem nine_le (D : ℕ) : 9*(D:ℚ)+16 ≤ 2^(9*D+16) := by
  have n := nat2 (9*D+16)
  push_cast at n
  exact n

set_option maxHeartbeats 400000 in
theorem valueMag_le (m D : ℕ) : valueMag m D ≤ 2^(valueBits m D) := by
  have b := ten_le m
  have n := nine_le D
  have s0 : (0:ℚ) ≤ stripMag m D := stripMag_nonneg m D
  have d0 : (0:ℚ) ≤ 9*(D:ℚ)+16 := by positivity
  have p0 : (0:ℚ) ≤ (10*(m:ℚ))^(9*D+16) := pow_nonneg (by positivity) _
  have x0 : (0:ℚ) ≤ (9*(D:ℚ)+16) * stripMag m D := mul_nonneg d0 s0
  have y0 : (0:ℚ) ≤ (9*(D:ℚ)+16) * stripMag m D * (10*(m:ℚ))^(9*D+16) := mul_nonneg x0 p0
  have inner : (9*(D:ℚ)+16) * stripMag m D ≤ 2^((9*D+16) + stripBits m D) :=
    mul2 d0 n s0 (stripMag_le m D)
  have pw : (10*(m:ℚ))^(9*D+16) ≤ 2^((m+4)*(9*D+16)) := pow2 (by positivity) b (9*D+16)
  have whole : (9*(D:ℚ)+16) * stripMag m D * (10*(m:ℚ))^(9*D+16) ≤
      2^(((9*D+16) + stripBits m D) + (m+4)*(9*D+16)) := mul2 x0 inner p0 pw
  have two0 : (0:ℚ) ≤ 2 := by norm_num
  have two1 : (2:ℚ) ≤ 2^1 := by norm_num
  have final := mul2 two0 two1 y0 whole
  unfold valueMag valueBits
  exact final

theorem strip_coeff_bits {m i : ℕ} (hi : i < m) (D : ℕ) :
    ∀ c ∈ stripPoly m D i, bounded c (2*(gaussDenBits D + areaDenBits D) + stripBits m D) := by
  intro c hc
  have g := (strip_grid hi D).1 c hc
  have L : gaussDen D * areaDen D ≤ 2^(gaussDenBits D + areaDenBits D) :=
    calc gaussDen D * areaDen D ≤ 2^(gaussDenBits D) * 2^(areaDenBits D) :=
          Nat.mul_le_mul (gaussDen_le D) (areaDen_le D)
      _ = 2^(gaussDenBits D + areaDenBits D) := (pow_add _ _ _).symm
  have Lp : 0 < gaussDen D * areaDen D := by
    unfold gaussDen areaDen
    positivity
  exact g.bounded Lp L (stripMag_le m D)

theorem stripValue_bits {m i : ℕ} (hi : i < m) (D : ℕ) :
    bounded (stripValue m D i) (2*stripDenBits D + valueBits m D) := by
  have Lp : 0 < stripDen D := by
    unfold stripDen gaussDen areaDen
    positivity
  exact (stripValue_fine hi D).bounded Lp (stripDen_le D) (valueMag_le m D)

theorem massSum_bits (m D : ℕ) :
    bounded (massSum m D) (2*stripDenBits D + (m + valueBits m D)) := by
  have Lp : 0 < stripDen D := by
    unfold stripDen gaussDen areaDen
    positivity
  have M : (m:ℚ) * valueMag m D ≤ 2^(m + valueBits m D) :=
    mul2 (by positivity) (nat2 m) (valueMag_nonneg m D) (valueMag_le m D)
  exact (massSum_fine D).bounded Lp (stripDen_le D) M

def normalizerArgBits (D K : ℕ) : ℕ := 2*areaDenBits D + ((3*D+5) + kernelBits D + K*(3*D+5))

theorem normalizer_bits (D K : ℕ) (hK : 1 ≤ K) :
    bounded (normalizer D K) (2 + 2*normalizerArgBits D K) := by
  have Lp : 0 < areaDen D := by
    unfold areaDen
    positivity
  have n := nat2 (3*D+5)
  push_cast at n
  have M : (3*D+5) * kernelMag D * (K:ℚ)^(3*D+5) ≤ 2^((3*D+5) + kernelBits D + K*(3*D+5)) :=
    mul2 (mul_nonneg (by positivity) (kernelMag_nonneg D))
      (mul2 (by positivity) n (kernelMag_nonneg D) (kernelMag_le D))
      (by positivity) (pow2 (Nat.cast_nonneg K) (nat2 K) _)
  have T : bounded (evQ (areaPoly D) K) (normalizerArgBits D K) :=
    (normalizerArg_fine D K hK).bounded Lp (areaDen_le D) M
  have one : bounded (1:ℚ) 0 := by
    unfold bounded RationalClearance.height
    decide +kernel
  have four : bounded (4:ℚ) 2 := by
    unfold bounded RationalClearance.height
    decide +kernel
  have sq := times_bound T T
  have d := divide one (times_bound four sq)
  unfold normalizer
  rw [pow_two]
  rw [show 0 + (2 + (normalizerArgBits D K + normalizerArgBits D K)) = 2 + 2*normalizerArgBits D K by
    ring] at d
  exact d

theorem product_bits (m D K : ℕ) (hK : 1 ≤ K) :
    bounded (normalizer D K * massSum m D)
      ((2 + 2*normalizerArgBits D K) + (2*stripDenBits D + (m + valueBits m D))) :=
  times_bound (normalizer_bits D K hK) (massSum_bits m D)

end MostLikelyDelaunay.HullTargetsSizes
