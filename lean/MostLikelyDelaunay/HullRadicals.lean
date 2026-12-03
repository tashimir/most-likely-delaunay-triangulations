-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.TaylorEvaluation
import MostLikelyDelaunay.NormalCDF
import Mathlib.Data.Nat.Sqrt

namespace MostLikelyDelaunay.HullRadicals
open TaylorIntegral TaylorBounds NormalCDF

def rootApprox (n q : ℕ) : ℚ :=
  ((Nat.sqrt (n*(2^q)^2):ℕ):ℚ)/(2:ℚ)^q

theorem root_error (n q : ℕ) :
    0≤Real.sqrt n-(rootApprox n q:ℝ) ∧ Real.sqrt n-(rootApprox n q:ℝ)≤1/(2:ℝ)^q := by
  let T:=n*(2^q)^2
  let z:=Nat.sqrt T
  have lo : (z:ℝ)^2≤(n:ℝ)*((2:ℝ)^q)^2 := by exact_mod_cast Nat.sqrt_le' T
  have hi : (n:ℝ)*((2:ℝ)^q)^2<((z:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' T
  let s:=Real.sqrt n
  have sn : 0≤s := Real.sqrt_nonneg _
  have sq : s^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have sp : (s*2^q)^2=(n:ℝ)*((2:ℝ)^q)^2 := by rw [mul_pow,sq]
  have l': (z:ℝ)≤s*2^q := by rw [←sp] at lo; nlinarith only [lo,sn,mul_nonneg sn (show 0≤(2:ℝ)^q by positivity)]
  have h': s*2^q≤(z:ℝ)+1 := by rw [←sp] at hi;exact (lt_of_abs_lt ((sq_lt_sq.mp hi).trans_eq (abs_of_nonneg (by positivity)))).le
  change 0≤s-(rootApprox n q:ℝ) ∧ s-(rootApprox n q:ℝ)≤1/(2:ℝ)^q
  simp only [rootApprox,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  change 0≤s-(z:ℝ)/2^q ∧ s-(z:ℝ)/2^q≤1/(2:ℝ)^q
  have e: 0<(2:ℝ)^q := by positivity
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ e).2 l')
  · field_simp;linarith

def normalApprox (q : ℕ) : ℚ :=
  let K:=q+10
  1/(2*integralQ (degree K) K)

theorem normal_error (q : ℕ) : |(normalApprox q:ℝ)-alpha|≤1/(2:ℝ)^q := by
  let K:=q+10
  let S : ℝ:=2^q
  let T : ℝ:=integralQ (degree K) K
  let ε:ℝ:=1/(128*S)
  have Sp : 0<S := by dsimp [S];positivity
  have S1 : 1≤S := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have f : |area K-T|≤ε := by
    have a:=integralQ_error K (2^q) (by dsimp [K];omega) (by positivity) (Nat.pow_le_pow_right (by decide) (by dsimp [K];omega))
      (K:ℚ) (by simp)
    simpa only [area,T,ε,S,Rat.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,neg_div] using a
  have w:=bracket (q+8) (by omega)
  have tr : 1-ε≤phi K := by
    have x : ((q+8:ℕ):ℝ)+2=K := by dsimp [K];push_cast;ring
    rw [x] at w
    have gain : 1/(8*(2:ℝ)^(q+8))≤ε := by dsimp [ε,S];rw [pow_add];apply one_div_le_one_div_of_le (by positivity);nlinarith only [Sp]
    linarith [w.2]
  have cf:=integral_formula (K:ℝ)
  have upper : phi K≤1 := MeasureTheory.measureReal_le_one
  have af : |alpha*T-alpha*area K|≤ε := by
    rw [←mul_sub,abs_mul,abs_of_pos alpha_range.1,abs_sub_comm]
    exact (mul_le_mul alpha_range.2 f (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have tiny : ε≤1/128 := by dsimp [ε];apply one_div_le_one_div_of_le (by norm_num);linarith
  have aT : 1/2-2*ε≤alpha*T ∧ alpha*T≤1/2+ε := by rcases abs_le.mp af with ⟨l,u⟩;constructor <;> linarith
  have Tp : 0<T := pos_of_mul_pos_right (by linarith [aT.1] : 0<alpha*T) alpha_range.1.le
  have bound : 1/4≤T := by nlinarith only [aT.1,tiny,mul_nonneg (sub_nonneg.mpr alpha_range.2) Tp.le]
  change |((1/(2*integralQ (degree K) (K:ℚ)):ℚ):ℝ)-alpha|≤1/S
  push_cast
  change |1/(2*T)-alpha|≤1/S
  rw [div_sub' (show 2*T≠0 by positivity),abs_div,abs_of_pos (by positivity : 0<2*T),div_le_iff₀ (by positivity : 0<2*T)]
  have lhs : |1-(2*T)*alpha|≤4*ε := abs_le.mpr ⟨by linarith [aT.2,show 0≤ε by dsimp [ε];positivity],by linarith [aT.1]⟩
  refine lhs.trans ?_
  dsimp [ε]
  field_simp
  linarith

end MostLikelyDelaunay.HullRadicals
