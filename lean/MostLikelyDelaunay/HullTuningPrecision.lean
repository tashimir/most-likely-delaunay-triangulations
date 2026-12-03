-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullRationalTuning
import MostLikelyDelaunay.HullCapRadius

namespace MostLikelyDelaunay.HullTuningPrecision
open HullEdgePolynomial HullCapIntegral HullTuningScales
open HullRationalTuning

theorem calibrate (e : Edge) {n U : ℕ} (sq : D e=n) (nz : 0<n)
    (bounds : Bounds (frame e (Real.sqrt n)) U) (shift : |(e.shift:ℝ)|≤1/4)
    {target S : ℚ} (Sp : 0<S) (Su : S≤1) (tp : 0≤target)
    (bracket : (target:ℝ) ≤ (S:ℝ)/(2:ℝ)^((3*U+5)^2+14))
    (q b : ℕ) (Sbits : RationalClearanceBits.bounded S b) :
    let k:=q+U.size
    let s:=tune e n U (q+1) target S k
    0<s ∧ s≤S ∧ RationalClearanceBits.bounded s (b+(k+1)+(k+1)) ∧
      |weight (frame e (Real.sqrt n)) s-(target:ℝ)|≤1/(2:ℝ)^q := by
  let F:=frame e (Real.sqrt n)
  have Snn : 0≤(S:ℝ) :=by exact_mod_cast Sp.le
  have S1 : (S:ℝ)≤1 :=by exact_mod_cast Su
  have inc:=HullCapRadius.in_disk F bounds shift (show |(S:ℝ)|≤1 by rwa [abs_of_nonneg Snn])
  obtain ⟨pos,cap,sz,err⟩:=HullRationalTuning.accuracy e sq nz bounds shift Sp Su tp bracket inc
    (q+1) (q+U.size) b Sbits
  refine ⟨pos,cap,sz,err.trans ?_⟩
  have Ubound : Real.sqrt (n:ℝ)≤U := (le_abs_self _).trans bounds.length
  have expSize : (U:ℝ)≤(2:ℝ)^U.size :=by exact_mod_cast (Nat.lt_size_self U).le
  have numer : (Real.sqrt n/4)*(S:ℝ) ≤ (2:ℝ)^U.size :=by
    have h:=mul_le_mul_of_nonneg_left S1 (show 0≤Real.sqrt (n:ℝ)/4 by positivity)
    linarith [Real.sqrt_nonneg (n:ℝ)]
  apply le_trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right numer (by positivity)))
  rw [show q+U.size+1=(q+1)+U.size by omega,pow_add (2:ℝ) (q+1) U.size,pow_succ (2:ℝ) q]
  apply le_of_eq
  field_simp
  ring

end MostLikelyDelaunay.HullTuningPrecision
