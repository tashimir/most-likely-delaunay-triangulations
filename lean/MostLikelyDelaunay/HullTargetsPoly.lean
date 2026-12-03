-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.TaylorBounds
import MostLikelyDelaunay.NormalCDF
import MostLikelyDelaunay.PlacementCostExpr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MostLikelyDelaunay.HullTargetsPoly

open MeasureTheory TaylorBounds
open scoped BigOperators Interval

abbrev Poly := List ℚ

noncomputable def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c:ℝ) + x * ev p x

def evQ : Poly → ℚ → ℚ
  | [], _ => 0
  | c :: p, x => c + x * evQ p x

@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl

@[simp] theorem ev_cons (c : ℚ) (p : Poly) (x : ℝ) : ev (c :: p) x = c + x * ev p x := rfl

theorem evQ_cast (p : Poly) (x : ℚ) : ((evQ p x : ℚ) : ℝ) = ev p x := by
  induction p with
  | nil => simp [evQ]
  | cons c p ih => simp [evQ, ih]

theorem continuous_ev (p : Poly) : Continuous (ev p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih =>
    have e : ev (c :: p) = fun x => (c:ℝ) + x * ev p x := rfl
    rw [e]
    exact continuous_const.add (continuous_id.mul ih)

def add : Poly → Poly → Poly
  | [], q => q
  | c :: p, [] => c :: p
  | a :: p, b :: q => (a + b) :: add p q

@[simp] theorem ev_add (p q : Poly) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add, ih]; ring

def scale (c : ℚ) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: scale c p

@[simp] theorem ev_scale (c : ℚ) (p : Poly) (x : ℝ) : ev (scale c p) x = c * ev p x := by
  induction p with
  | nil => simp [scale]
  | cons a p ih => simp [scale, ih]; ring

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

@[simp] theorem ev_mul (p q : Poly) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih => simp [mul, ih]; ring

def comp : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add [a] (mul q (comp p q))

@[simp] theorem ev_comp (p q : Poly) (x : ℝ) : ev (comp p q) x = ev p (ev q x) := by
  induction p with
  | nil => simp [comp]
  | cons a p ih => simp [comp, ih]

def series (f : ℕ → ℚ) : ℕ → Poly
  | 0 => []
  | n+1 => f 0 :: series (fun i => f (i+1)) n

theorem ev_series (f : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    ev (series f n) x = ∑ i ∈ Finset.range n, (f i : ℝ) * x^i := by
  induction n generalizing f with
  | zero => simp [series]
  | succ n ih =>
    rw [series, ev_cons, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

def antiFrom : ℕ → Poly → Poly
  | _, [] => []
  | k, c :: p => (c / (k+1 : ℕ)) :: antiFrom (k+1) p

def anti (p : Poly) : Poly := 0 :: antiFrom 0 p

private theorem antiFrom_deriv (p : Poly) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => y^(k+1) * ev (antiFrom k p) y) (x^k * ev p x) x := by
  induction p generalizing k with
  | nil => simpa [antiFrom] using hasDerivAt_const x (0:ℝ)
  | cons c p ih =>
    have e : (fun y : ℝ => y^(k+1) * ev (antiFrom k (c :: p)) y) =
        fun y => ((c / (k+1:ℕ) : ℚ) : ℝ) * y^(k+1) + y^(k+1+1) * ev (antiFrom (k+1) p) y := by
      funext y
      simp only [antiFrom, ev_cons]
      ring
    rw [e]
    have d := ((hasDerivAt_pow (k+1) x).const_mul (((c / (k+1:ℕ) : ℚ) : ℝ))).add (ih (k+1))
    convert d using 1
    simp only [ev_cons, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

theorem ev_anti_deriv (p : Poly) (x : ℝ) : HasDerivAt (ev (anti p)) (ev p x) x := by
  have h := antiFrom_deriv p 0 x
  simp only [zero_add, pow_one, pow_zero, one_mul] at h
  have e : ev (anti p) = fun y => y * ev (antiFrom 0 p) y := by
    funext y
    simp [anti]
  rw [e]
  exact h

@[simp] theorem ev_anti_zero (p : Poly) : ev (anti p) 0 = 0 := by simp [anti]

theorem integral_ev (p : Poly) (a b : ℝ) :
    ∫ x in a..b, ev p x = ev (anti p) b - ev (anti p) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ev_anti_deriv p x)
    ((continuous_ev p).intervalIntegrable a b)

def integral (p : Poly) (a b : ℚ) : ℚ := evQ (anti p) b - evQ (anti p) a

theorem integral_spec (p : Poly) (a b : ℚ) :
    ∫ x in (a:ℝ)..(b:ℝ), ev p x = (integral p a b : ℝ) := by
  rw [integral_ev, integral]
  push_cast
  rw [evQ_cast, evQ_cast]

def expSeries (D : ℕ) : Poly := series (fun i => 1 / (i.factorial : ℚ)) (D+1)

theorem ev_expSeries (D : ℕ) (y : ℝ) : ev (expSeries D) y = partialExp D y := by
  rw [expSeries, ev_series, partialExp]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

def gaussPoly (D : ℕ) : Poly := comp (expSeries D) [0, 0, -1/2]

theorem ev_gaussPoly (D : ℕ) (z : ℝ) : ev (gaussPoly D) z = partialExp D (-(z^2/2)) := by
  rw [gaussPoly, ev_comp, ev_expSeries]
  congr 1
  simp only [ev_cons, ev_nil]
  push_cast
  ring

def areaPoly (D : ℕ) : Poly := anti (gaussPoly D)

theorem ev_areaPoly (D : ℕ) (r : ℝ) :
    ev (areaPoly D) r = ∫ t in (0:ℝ)..r, ev (gaussPoly D) t := by
  rw [areaPoly, integral_ev, ev_anti_zero, sub_zero]

theorem gauss_error {K : ℕ} {z : ℝ} (hz : |z| ≤ K) :
    |Real.exp (-(z^2)/2) - ev (gaussPoly (degree K)) z| * (K * (128 * (2:ℝ)^K)) ≤ 1 := by
  have sq : z^2 ≤ (K:ℝ)^2 := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have c := cutoff K (2^K) le_rfl (w := z^2/2) (by positivity) (by linarith)
  push_cast at c
  rw [ev_gaussPoly, neg_div]
  calc _ = |Real.exp (-(z^2/2)) - partialExp (degree K) (-(z^2/2))| * (K:ℝ) * (128 * (2:ℝ)^K) := by
          ring
    _ ≤ 1 := c

theorem gauss_error' {K : ℕ} (hK : 0 < K) {z : ℝ} (hz : |z| ≤ K) :
    |Real.exp (-(z^2)/2) - ev (gaussPoly (degree K)) z| ≤ 1 / (128 * (2:ℝ)^K) := by
  have h := gauss_error hz
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ |Real.exp (-(z^2)/2) - ev (gaussPoly (degree K)) z| * (K * (128 * (2:ℝ)^K)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          nlinarith [show (0:ℝ) < 2^K by positivity]
    _ ≤ 1 := h

theorem area_error {K : ℕ} (hK : 0 < K) {r : ℝ} (hr : |r| ≤ K) :
    |NormalCDF.area r - ev (areaPoly (degree K)) r| ≤ 1 / (128 * (2:ℝ)^K) := by
  have kpos : (0:ℝ) < K := by exact_mod_cast hK
  have i1 : IntervalIntegrable (fun t : ℝ => Real.exp (-(t^2)/2)) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t^2)/2)).intervalIntegrable 0 r
  have i2 : IntervalIntegrable (ev (gaussPoly (degree K))) volume 0 r :=
    (continuous_ev _).intervalIntegrable 0 r
  rw [ev_areaPoly, NormalCDF.area, ← intervalIntegral.integral_sub i1 i2]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := r)
    (C := 1 / (K * (128 * (2:ℝ)^K)))
    (f := fun t => Real.exp (-(t^2)/2) - ev (gaussPoly (degree K)) t) (fun t ht => by
      have size : |t| ≤ K := by
        have h := Real.dist_le_of_mem_uIcc (Set.uIoc_subset_uIcc ht)
          (Set.left_mem_uIcc (a := (0:ℝ)) (b := r))
        simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg] at h
        exact h.trans hr
      rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]
      exact gauss_error size)
  rw [Real.norm_eq_abs, sub_zero] at est
  calc _ ≤ 1 / (K * (128 * (2:ℝ)^K)) * |r| := est
    _ ≤ 1 / (K * (128 * (2:ℝ)^K)) * K := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 1 / (128 * (2:ℝ)^K) := by field_simp

def dyadic (x : ℚ) (n : ℕ) : ℚ := (⌊x * 2^n⌋ : ℚ) / 2^n

theorem dyadic_error (x : ℚ) (n : ℕ) : |dyadic x n - x| ≤ 1 / 2^n := by
  have h1 := Int.floor_le (x * 2^n)
  have h2 := Int.lt_floor_add_one (x * 2^n)
  have pos : (0:ℚ) < 2^n := by positivity
  have e : dyadic x n - x = ((⌊x * 2^n⌋ : ℚ) - x * 2^n) / 2^n := by
    rw [dyadic]
    field_simp
  rw [e, abs_div, abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  rw [abs_le]
  constructor <;> linarith

theorem dyadic_error_real (x : ℚ) (n : ℕ) : |(dyadic x n : ℝ) - x| ≤ 1 / 2^n := by
  have h : ((|dyadic x n - x| : ℚ) : ℝ) ≤ ((1 / 2^n : ℚ) : ℝ) := Rat.cast_le.mpr (dyadic_error x n)
  push_cast at h
  exact h

theorem dyadic_bits {x : ℚ} {b : ℕ} (hx : |x| ≤ 2^b) (n : ℕ) :
    RationalClearanceBits.bounded (dyadic x n) (2*n+b+1) := by
  have h1 := Int.floor_le (x * 2^n)
  have h2 := Int.lt_floor_add_one (x * 2^n)
  have ax : |x * 2^n| ≤ 2^b * 2^n := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^n)]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have one : (1:ℚ) ≤ 2^b * 2^n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num))
  have zq : |((⌊x * 2^n⌋ : ℤ) : ℚ)| ≤ 2^(n+b+1) := by
    rw [abs_le] at ax ⊢
    rw [show n+b+1 = b+n+1 by omega, pow_succ, pow_add]
    constructor <;> linarith
  have zi : |⌊x * 2^n⌋| ≤ (2:ℤ)^(n+b+1) := by exact_mod_cast zq
  have za : ⌊x * 2^n⌋.natAbs ≤ 2^(n+b+1) := by
    have e := Int.natCast_natAbs ⌊x * 2^n⌋
    have : ((⌊x * 2^n⌋.natAbs : ℕ) : ℤ) ≤ ((2^(n+b+1) : ℕ) : ℤ) := by
      rw [e]
      push_cast
      exact zi
    exact_mod_cast this
  have num : RationalClearanceBits.bounded ((⌊x * 2^n⌋ : ℤ) : ℚ) (n+b+1) := by
    simp only [RationalClearanceBits.bounded, RationalClearance.height, Rat.num_intCast,
      Rat.den_intCast, max_le_iff]
    exact ⟨za, Nat.one_le_two_pow⟩
  have den : RationalClearanceBits.bounded ((2:ℚ)^n) n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      PlacementCostExpr.nat_bounded (show (2:ℕ)^n ≤ 2^n from le_rfl)
  have h := RationalClearanceBits.divide num den
  rw [show n+b+1+n = 2*n+b+1 by omega] at h
  exact h

end MostLikelyDelaunay.HullTargetsPoly
