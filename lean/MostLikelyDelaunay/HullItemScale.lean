-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTuningPrecision
import MostLikelyDelaunay.HullScaleBudget

namespace MostLikelyDelaunay.HullItemScale
open HullEdgePolynomial HullCapIntegral HullTuningScales
open HullRationalTuning HullScaleBudget RationalClearanceBits

def precision (U m A : ℕ) := m+2*k U m A+16+2*(2*m+4).size
noncomputable def beta (U m A : ℕ) : ℝ := 1/((2:ℝ)^m*((2:ℝ)^k U m A)^2*2^16*((2*m+4:ℕ):ℝ)^2)
def bits (U m A : ℕ) := 11+U.size+(k U m A).size
def result (e : Edge) (n U m A a : ℕ) :=
  let q:=precision U m A
  tune e n U (q+1) (target U m A a) (limit U m A) (q+U.size)

private theorem prec (U m A : ℕ) : 1/(2:ℝ)^precision U m A≤beta U m A :=by
  let N:=2*m+4
  have np : 0<(N:ℝ) :=by dsimp [N];positivity
  have nbits : (N:ℝ)≤(2:ℝ)^N.size :=by exact_mod_cast (Nat.lt_size_self N).le
  change 1/(2:ℝ)^(m+2*k U m A+16+2*N.size) ≤ 1/((2:ℝ)^m*((2:ℝ)^k U m A)^2*2^16*(N:ℝ)^2)
  apply one_div_le_one_div_of_le (by positivity)
  rw [show 2*k U m A=k U m A*2 by omega,show 2*N.size=N.size*2 by omega]
  simp only [pow_add,pow_mul]
  gcongr

private theorem limit_bits (U m A : ℕ) : bounded (limit U m A) (bits U m A) := by
  have Z : bounded (1:ℚ) 0 :=by unfold bounded RationalClearance.height; decide
  have C := PlacementCostExpr.nat_bounded (n:=1600) (B:=11) (by decide)
  have TU := PlacementCostExpr.nat_bounded (Nat.lt_size_self U).le
  have TK := PlacementCostExpr.nat_bounded (Nat.lt_size_self (k U m A)).le
  have B:=divide Z (times_bound (times_bound C TU) TK)
  simpa only [limit,bits,Nat.zero_add,Nat.cast_ofNat] using B

theorem calibrate (e : Edge) {n U m A a : ℕ} (large : 100≤U) (ha : a≤A)
    (sq : D e=n) (nz : 0<n) (bounds : Bounds (frame e (Real.sqrt n)) U)
    (shift : |(e.shift:ℝ)|≤1/4) :
    let s:=result e n U m A a
    let j:=precision U m A+U.size
    0<s ∧ s≤limit U m A ∧ bounded s (bits U m A+(j+1)+(j+1)) ∧
        |weight (frame e (Real.sqrt n)) s-(target U m A a:ℝ)|≤beta U m A := by
  obtain ⟨lp,lu⟩:=limit_valid large m A
  have tp : 0≤target U m A a := by unfold target; positivity
  obtain ⟨p,l,b,err⟩:=HullTuningPrecision.calibrate e sq nz bounds shift lp lu tp
    (bracket large ha) (precision U m A) (bits U m A) (limit_bits U m A)
  exact ⟨p,l,b,err.trans (prec U m A)⟩

theorem dyadic_lower {x : ℚ} {t : ℕ} (xp : 0<x) (bound : bounded x t) :
    1/(2:ℝ)^t ≤ (x:ℝ) := by
  have cap : x.den ≤ 2^t := (le_max_right _ _).trans bound
  have den : 0<(x.den:ℚ) :=by exact_mod_cast x.pos
  have num : (1:ℚ)≤(x.num:ℚ) :=by exact_mod_cast (show (1:ℤ)≤x.num from Rat.num_pos.mpr xp)
  have h : (1:ℚ)/2^t≤x :=by
    calc _ ≤ 1/(x.den:ℚ) := one_div_le_one_div_of_le den (by exact_mod_cast cap)
         _ ≤ (x.num:ℚ)/x.den := div_le_div_of_nonneg_right num den.le
         _ = x := x.num_div_den
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h

end MostLikelyDelaunay.HullItemScale
