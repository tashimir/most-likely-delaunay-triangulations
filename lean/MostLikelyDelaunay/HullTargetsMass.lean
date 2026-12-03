-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTargetsPoly
import MostLikelyDelaunay.HullTargetsSection

namespace MostLikelyDelaunay.HullTargetsMass

open MeasureTheory Set TaylorBounds NormalCDF
open HullTargetsPoly HullTargetsSection
open scoped BigOperators Interval

def range (m q : ℕ) : ℕ := 15*m^2 + q + 10

def taylorDegree (m q : ℕ) : ℕ := degree (range m q)

def cutSlope (m i : ℕ) : ℚ := 2*(i:ℚ) + 1 - m

def cutIntercept (m i : ℕ) : ℚ := cutSlope m i * (10*m) - 20*i*(i+1) - 10*(m:ℚ)^2

def stripPoly (m D i : ℕ) : Poly :=
  mul (gaussPoly D) (add [evQ (areaPoly D) (10*(m:ℚ)^2)]
    (scale (-1) (comp (areaPoly D) [cutIntercept m i, cutSlope m i])))

attribute [local irreducible] gaussPoly areaPoly stripPoly

def stripValue (m D i : ℕ) : ℚ :=
  integral (stripPoly m D i) (20*(i:ℚ) - 10*m) (20*(i:ℚ) - 10*m + 20)

def massSum (m D : ℕ) : ℚ := ∑ i ∈ Finset.range m, stripValue m D i

def normalizer (D K : ℕ) : ℚ := 1 / (4 * (evQ (areaPoly D) K)^2)

def probeMassQ (m q : ℕ) : ℚ :=
  dyadic (normalizer (taylorDegree m q) (range m q) * massSum m (taylorDegree m q)) (q+1)

theorem alpha_bounds : 1/3 ≤ alpha ∧ alpha ≤ 1/2 := by
  have a : 2 ≤ Real.sqrt (2*Real.pi) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [Real.two_le_pi])
  have b : Real.sqrt (2*Real.pi) ≤ 3 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [Real.pi_le_four]⟩
  unfold alpha
  constructor
  · rw [← one_div]; exact one_div_le_one_div_of_le (by linarith) b
  · rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) a

theorem area_abs (x : ℝ) : |area x| ≤ 3/2 := by
  have f := integral_formula x
  have p : 0 ≤ phi x ∧ phi x ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have ha := alpha_bounds
  have h : |alpha * area x| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith [p.1, p.2]
  rw [abs_mul, abs_of_pos (by linarith [ha.1] : (0:ℝ) < alpha)] at h
  nlinarith [mul_nonneg (show (0:ℝ) ≤ alpha - 1/3 by linarith [ha.1]) (abs_nonneg (area x))]

theorem cut_eq (m i : ℕ) (z : ℝ) : cut m i z = (cutIntercept m i : ℝ) + z * (cutSlope m i : ℝ) := by
  unfold cut cutIntercept cutSlope HullSupport.slope
  push_cast
  ring

theorem strip_error {m i : ℕ} (hi : i < m) (q : ℕ) :
    |(∫ z in left m i..left m i + 20,
        Real.exp (-(z^2)/2) * (area (10*(m:ℝ)^2) - area (cut m i z)))
      - (stripValue m (taylorDegree m q) i : ℝ)| ≤ 120 * (1 / (128 * (2:ℝ)^(range m q))) := by
  have Kpos : 0 < range m q := by unfold range; omega
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hi1 : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have Kge : 15*(m:ℝ)^2 + 10 ≤ range m q := by
    unfold range
    push_cast
    linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  set ε : ℝ := 1 / (128 * (2:ℝ)^(range m q)) with hε
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ 1/2 := by
    rw [hε]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [one_le_pow₀ (M₀ := ℝ) (by norm_num : (1:ℝ) ≤ 2) (n := range m q)]
  have carea : Continuous area := by
    have h := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t^2)/2)).intervalIntegrable a b) 0
    exact h
  have ccut : Continuous (cut m i) := by unfold cut; fun_prop
  have c1 : Continuous fun z => Real.exp (-(z^2)/2) * (area (10*(m:ℝ)^2) - area (cut m i z)) := by
    fun_prop
  have ea : ((20*(i:ℚ) - 10*m : ℚ) : ℝ) = left m i := by unfold left; push_cast; ring
  have eb : ((20*(i:ℚ) - 10*m + 20 : ℚ) : ℝ) = left m i + 20 := by unfold left; push_cast; ring
  rw [stripValue, ← integral_spec, ea, eb, ← intervalIntegral.integral_sub
    (c1.intervalIntegrable _ _) ((continuous_ev _).intervalIntegrable _ _)]
  have bound : ∀ z ∈ Ι (left m i) (left m i + 20),
      ‖Real.exp (-(z^2)/2) * (area (10*(m:ℝ)^2) - area (cut m i z))
        - ev (stripPoly m (taylorDegree m q) i) z‖ ≤ 6 * ε := by
    intro z hz
    rw [Set.uIoc_of_le (by linarith)] at hz
    obtain ⟨z1, z2⟩ := hz
    have cb := cut_bounds hi z1.le z2
    unfold left at z1 z2
    have zK : |z| ≤ (range m q : ℝ) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have cK : |cut m i z| ≤ (range m q : ℝ) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have tK : |10*(m:ℝ)^2| ≤ (range m q : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have pe : ev (stripPoly m (taylorDegree m q) i) z =
        ev (gaussPoly (taylorDegree m q)) z * (ev (areaPoly (taylorDegree m q)) (10*(m:ℝ)^2)
          - ev (areaPoly (taylorDegree m q)) (cut m i z)) := by
      simp only [stripPoly, ev_mul, ev_add, ev_scale, ev_comp, ev_cons, ev_nil, evQ_cast,
        mul_zero, add_zero]
      rw [← cut_eq]
      push_cast
      ring
    rw [Real.norm_eq_abs, pe]
    set E := Real.exp (-(z^2)/2) with hE
    set G := ev (gaussPoly (taylorDegree m q)) z with hG
    set a0 := area (10*(m:ℝ)^2) with ha0
    set a1 := area (cut m i z) with ha1
    set t0 := ev (areaPoly (taylorDegree m q)) (10*(m:ℝ)^2) with ht0
    set t1 := ev (areaPoly (taylorDegree m q)) (cut m i z) with ht1
    have g1 : |E - G| ≤ ε := gauss_error' Kpos zK
    have e0 : |a0 - t0| ≤ ε := area_error Kpos tK
    have e1 : |a1 - t1| ≤ ε := area_error Kpos cK
    have v0 : |a0| ≤ 3/2 := area_abs _
    have v1 : |a1| ≤ 3/2 := area_abs _
    have E0 : 0 < E := Real.exp_pos _
    have hV : |a0 - a1| ≤ 3 := (abs_sub _ _).trans (by linarith)
    have hW : |(a0 - t0) - (a1 - t1)| ≤ 2*ε := (abs_sub _ _).trans (by linarith)
    have E1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have hGb : |G| ≤ 1 + ε := by
      have h : |G| ≤ |E| + |E - G| := by
        calc |G| = |E - (E - G)| := by rw [sub_sub_cancel]
          _ ≤ |E| + |E - G| := abs_sub _ _
      rw [abs_of_pos E0] at h
      linarith
    have key : E * (a0 - a1) - G * (t0 - t1) = (E - G) * (a0 - a1) + G * ((a0 - t0) - (a1 - t1)) := by
      ring
    rw [key]
    clear_value E G a0 a1 t0 t1 ε
    clear hE hG ha0 ha1 ht0 ht1 pe hε key
    calc |(E - G) * (a0 - a1) + G * ((a0 - t0) - (a1 - t1))|
        ≤ |E - G| * |a0 - a1| + |G| * |(a0 - t0) - (a1 - t1)| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ ε*3 + (1+ε)*(2*ε) :=
          add_le_add (mul_le_mul g1 hV (abs_nonneg _) ε0) (mul_le_mul hGb hW (abs_nonneg _) (by linarith))
      _ ≤ 6*ε := by nlinarith [mul_nonneg ε0 (show (0:ℝ) ≤ 1/2 - ε by linarith)]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const bound
  rw [Real.norm_eq_abs] at est
  calc _ ≤ 6 * ε * |left m i + 20 - left m i| := est
    _ = 120 * ε := by
      rw [add_sub_cancel_left, abs_of_pos (by norm_num : (0:ℝ) < 20)]
      ring

theorem normalizer_error (m q : ℕ) :
    |(normalizer (taylorDegree m q) (range m q) : ℝ) - alpha^2| ≤ 6 * (1/(2:ℝ)^(range m q)) := by
  have K3 : 3 ≤ range m q := by unfold range; omega
  have Kpos : 0 < range m q := by omega
  set K := range m q with hK
  set ε₀ : ℝ := 1/(2:ℝ)^K with hε₀
  have ε0 : 0 < ε₀ := by positivity
  have ε8 : ε₀ ≤ 1/8 := by
    rw [hε₀]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ 2^K := pow_le_pow_right₀ (by norm_num) K3
  have hα := alpha_bounds
  set T : ℝ := ev (areaPoly (taylorDegree m q)) K with hT
  have err : |area K - T| ≤ ε₀/128 := by
    have h := area_error Kpos (r := K) (by rw [abs_of_nonneg (Nat.cast_nonneg K)])
    have e : 1 / (128 * (2:ℝ)^K) = ε₀/128 := by rw [hε₀]; ring
    rw [e] at h
    exact h
  have f := integral_formula (K:ℝ)
  have sym := symmetry (K:ℝ)
  have tail : phi (-(K:ℝ)) ≤ ε₀/2 := by
    have b := (bracket (K-2) (by omega)).1
    have e : ((K-2:ℕ):ℝ) + 2 = K := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at b
    have p : (2:ℝ)^K = 2^(K-2) * 2^2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc phi (-(K:ℝ)) ≤ 1/(8*(2:ℝ)^(K-2)) := b
      _ = ε₀/2 := by rw [hε₀, p]; ring
  have ptail : 0 ≤ phi (-(K:ℝ)) := measureReal_nonneg
  have key : 2*alpha*T - 1 = 2*alpha*(T - area K) - 2*phi (-(K:ℝ)) := by
    linear_combination (-2) * f + 2 * sym
  have e1 : |2*alpha*T - 1| ≤ 2*ε₀ := by
    rw [key]
    have h1 : |2*alpha*(T - area K)| ≤ ε₀/128 := by
      rw [abs_mul, abs_of_pos (by linarith [hα.1] : (0:ℝ) < 2*alpha), abs_sub_comm]
      calc 2*alpha*|area K - T| ≤ 1 * (ε₀/128) :=
            mul_le_mul (by linarith [hα.2]) err (abs_nonneg _) (by norm_num)
        _ = ε₀/128 := one_mul _
    calc |2*alpha*(T - area K) - 2*phi (-(K:ℝ))|
        ≤ |2*alpha*(T - area K)| + |2*phi (-(K:ℝ))| := abs_sub _ _
      _ ≤ ε₀/128 + ε₀ := by
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*phi (-(K:ℝ)))]
          linarith
      _ ≤ 2*ε₀ := by linarith
  have areaLo : 1 - ε₀ ≤ area K := by
    have h : 1/2 - ε₀/2 ≤ alpha * area K := by linarith
    nlinarith [hα.1, hα.2]
  have areaHi : area K ≤ 3/2 := (le_abs_self _).trans (area_abs _)
  have errAbs := abs_le.mp err
  have Tlo : 1/2 ≤ T := by linarith
  have Thi : T ≤ 2 := by linarith
  have e2 : |2*alpha*T + 1| ≤ 3 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have d1 : 1 ≤ 4*T^2 := by nlinarith
  have norm_eq : (normalizer (taylorDegree m q) K : ℝ) = 1/(4*T^2) := by
    rw [hT, normalizer]
    push_cast
    rw [evQ_cast]
    push_cast
    rfl
  rw [norm_eq]
  have Tne : T ≠ 0 := by linarith
  have iden : 1/(4*T^2) - alpha^2 = -((2*alpha*T - 1)*(2*alpha*T + 1))/(4*T^2) := by
    field_simp
    ring
  rw [iden, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4*T^2)]
  calc |2*alpha*T - 1| * |2*alpha*T + 1| / (4*T^2) ≤ |2*alpha*T - 1| * |2*alpha*T + 1| :=
        div_le_self (by positivity) d1
    _ ≤ (2*ε₀) * 3 := mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    _ = 6 * ε₀ := by ring

private theorem room (m q : ℕ) : (70 + (m:ℝ)) * (1/(2:ℝ)^(range m q)) ≤ 1/2^(q+1) := by
  have p1 : m ≤ 2^(15*m^2) := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have p2 : 1 ≤ 2^(15*m^2) := Nat.one_le_two_pow
  have big : 70 + m ≤ 2^(15*m^2) * 2^9 := by
    have : (2:ℕ)^9 = 512 := by norm_num
    rw [this]
    linarith
  have bigR : (70 + (m:ℝ)) ≤ (2:ℝ)^(15*m^2) * 2^9 := by exact_mod_cast big
  have e : range m q = (15*m^2 + 9) + (q+1) := by unfold range; ring
  rw [e, pow_add, pow_add]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have pq : (0:ℝ) < 2^(q+1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right bigR pq.le]

theorem approx_error {m : ℕ} (hm : 0 < m) (q : ℕ) :
    |((normalizer (taylorDegree m q) (range m q) * massSum m (taylorDegree m q) : ℚ) : ℝ)
      - probeMass m| ≤ 1/2^(q+1) := by
  set K := range m q with hK
  set ε₀ : ℝ := 1/(2:ℝ)^K with hε₀
  have ε0 : 0 < ε₀ := by positivity
  set X : ℝ := ∑ i ∈ Finset.range m, ∫ z in left m i..left m i + 20,
    Real.exp (-(z^2)/2) * (area (10*(m:ℝ)^2) - area (cut m i z)) with hX
  set Xt : ℝ := (massSum m (taylorDegree m q) : ℝ) with hXt
  set h : ℝ := (normalizer (taylorDegree m q) K : ℝ) with hh
  have hB : probeMass m = alpha^2 * X := mass_formula m
  have mK : (m:ℝ) * ε₀ ≤ 1 := by
    have p1 : m ≤ 2^K := (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by rw [hK]; unfold range; nlinarith))
    have p1r : (m:ℝ) ≤ 2^K := by exact_mod_cast p1
    rw [hε₀, mul_one_div, div_le_one (by positivity)]
    exact p1r
  have hS : |X - Xt| ≤ m * ε₀ := by
    rw [hXt, massSum, Rat.cast_sum, hX, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ i ∈ Finset.range m,
        |(∫ z in left m i..left m i + 20,
          Real.exp (-(z^2)/2) * (area (10*(m:ℝ)^2) - area (cut m i z)))
          - (stripValue m (taylorDegree m q) i : ℝ)| ≤ ε₀ := by
      intro i hi
      have s := strip_error (Finset.mem_range.mp hi) q
      have e : 120 * (1 / (128 * (2:ℝ)^(range m q))) = (120/128) * ε₀ := by rw [hε₀]; ring
      rw [e] at s
      linarith
    calc _ ≤ ∑ i ∈ Finset.range m, ε₀ := Finset.sum_le_sum each
      _ = m * ε₀ := by simp
  have hN : |h - alpha^2| ≤ 6 * ε₀ := normalizer_error m q
  have hα := alpha_bounds
  have Bb := probeMass_bounds hm
  have α2lo : 1/9 ≤ alpha^2 := by nlinarith [hα.1]
  have α2hi : alpha^2 ≤ 1/4 := by nlinarith [hα.1, hα.2]
  have X0 : 0 ≤ X := by
    by_contra hneg
    have hneg' : X < 0 := not_le.mp hneg
    nlinarith [mul_neg_of_pos_of_neg (show (0:ℝ) < alpha^2 by linarith) hneg']
  have X9 : X ≤ 9 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ alpha^2 - 1/9 by linarith) X0]
  have Xt10 : |Xt| ≤ 10 := by
    have : |Xt| ≤ |X| + |X - Xt| := by
      calc |Xt| = |X - (X - Xt)| := by rw [sub_sub_cancel]
        _ ≤ |X| + |X - Xt| := abs_sub _ _
    rw [abs_of_nonneg X0] at this
    linarith
  have cast : ((normalizer (taylorDegree m q) K * massSum m (taylorDegree m q) : ℚ) : ℝ) = h * Xt := by
    rw [hh, hXt]
    push_cast
    rfl
  rw [cast, hB]
  have iden : h * Xt - alpha^2 * X = (h - alpha^2) * Xt + alpha^2 * (Xt - X) := by ring
  rw [iden]
  calc |(h - alpha^2) * Xt + alpha^2 * (Xt - X)|
      ≤ |h - alpha^2| * |Xt| + alpha^2 * |Xt - X| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg alpha)]
    _ ≤ (6*ε₀)*10 + (1/4)*(m*ε₀) := by
        rw [abs_sub_comm Xt X]
        gcongr
    _ ≤ (70 + (m:ℝ)) * ε₀ := by nlinarith
    _ ≤ 1/2^(q+1) := room m q

theorem probeMassQ_error {m : ℕ} (hm : 0 < m) (q : ℕ) :
    |(probeMassQ m q : ℝ) - probeMass m| ≤ 1/2^q := by
  have a := approx_error hm q
  have r := dyadic_error_real
    (normalizer (taylorDegree m q) (range m q) * massSum m (taylorDegree m q)) (q+1)
  have t := abs_sub_le (probeMassQ m q : ℝ)
    ((normalizer (taylorDegree m q) (range m q) * massSum m (taylorDegree m q) : ℚ) : ℝ)
    (probeMass m)
  have e : (1:ℝ)/2^(q+1) + 1/2^(q+1) = 1/2^q := by rw [pow_succ]; ring
  rw [probeMassQ] at t ⊢
  linarith

theorem probeMassQ_bits {m : ℕ} (hm : 0 < m) (q : ℕ) :
    RationalClearanceBits.bounded (probeMassQ m q) (2*q+4) := by
  have a := approx_error hm q
  have Bb := probeMass_bounds hm
  have small : (1:ℝ)/2^(q+1) ≤ 1 := by
    apply div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hY : |((normalizer (taylorDegree m q) (range m q) * massSum m (taylorDegree m q) : ℚ) : ℝ)|
      ≤ 2 := by
    rw [abs_le] at a ⊢
    constructor <;> linarith [Bb.1, Bb.2]
  have hYq : |normalizer (taylorDegree m q) (range m q) * massSum m (taylorDegree m q)| ≤ 2^1 := by
    rw [pow_one]
    exact_mod_cast hY
  have h := dyadic_bits hYq (q+1)
  rw [show 2*(q+1)+1+1 = 2*q+4 by ring] at h
  exact h

end MostLikelyDelaunay.HullTargetsMass
