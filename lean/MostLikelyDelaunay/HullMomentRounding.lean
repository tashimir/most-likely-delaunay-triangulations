-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullRadicals

namespace MostLikelyDelaunay.HullMomentRounding
open HullRadicals NormalCDF

def digits (q b : ℕ) := q+2*b+8

def value (A B : ℚ) (n q b : ℕ) : ℚ :=
  let k:=digits q b
  normalApprox k^4*(A+B*rootApprox n k)

private theorem power_error {a t δ : ℝ} (ha : |a|≤1) (ht : |t|≤2) (h : |t-a|≤δ) :
    |t^4-a^4|≤15*δ := by
  have eq : t^4-a^4=(t-a)*(t^3+t^2*a+t*a^2+a^3) := by ring
  have m : |t^3+t^2*a+t*a^2+a^3|≤15 := by
    calc
      _≤((|t^3|+|t^2*a|)+|t*a^2|)+|a^3| :=
        (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)
      _≤((2^3+2^2*1)+2*1^2)+1^3 := by simp only [abs_mul,abs_pow];gcongr
      _=_ := by norm_num
  rw [eq,abs_mul,mul_comm (15:ℝ)]
  exact mul_le_mul h m (abs_nonneg _) ((abs_nonneg _).trans h)

theorem error (A B : ℚ) (n q b : ℕ) (ha : |(A:ℝ)|≤2^b) (hb : |(B:ℝ)|≤2^b)
    (hr : Real.sqrt n≤2^b) :
    |(value A B n q b:ℝ)-alpha^4*((A:ℝ)+(B:ℝ)*Real.sqrt n)|≤1/(2:ℝ)^q := by
  let k:=digits q b
  let δ:ℝ:=1/(2:ℝ)^k
  let α':ℝ:=normalApprox k
  let r':ℝ:=rootApprox n k
  let W:ℝ:=(2:ℝ)^b
  have one : 1≤W := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have sm : δ≤1 := by dsimp [δ];rw [one_div];exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have pos : 0≤δ := by dsimp [δ];positivity
  have a1 : |alpha|≤1 := by rw [abs_of_pos alpha_range.1];exact alpha_range.2
  have err : |α'-alpha|≤δ := normal_error k
  have αbound : |α'|≤2 := by
    calc _=|(α'-alpha)+alpha| := by ring_nf
         _≤|α'-alpha|+|alpha| := abs_add_le ..
         _≤_ := by linarith
  have rErr : |r'-Real.sqrt n|≤δ := by
    rw [abs_sub_comm,abs_of_nonneg (root_error n k).1]; exact (root_error n k).2
  have trueval : |(A:ℝ)+(B:ℝ)*Real.sqrt n|≤2*(W*W) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc _≤W + W*W := add_le_add ha (mul_le_mul hb hr (Real.sqrt_nonneg _) (by dsimp [W];positivity))
         _≤_ := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (by dsimp [W]; positivity : 0≤W)]
  have α4 : |α'^4|≤16 := by rw [abs_pow];exact (pow_le_pow_left₀ (abs_nonneg _) αbound _).trans_eq (by norm_num)
  have exact_eq :
      α'^4*((A:ℝ)+B*r')-alpha^4*((A:ℝ)+B*Real.sqrt n)=
      (α'^4-alpha^4)*((A:ℝ)+B*Real.sqrt n)+α'^4*B*(r'-Real.sqrt n) := by ring
  simp only [value,Rat.cast_mul,Rat.cast_add,Rat.cast_pow]
  change |α'^4*((A:ℝ)+B*r')-alpha^4*((A:ℝ)+B*Real.sqrt n)|≤_
  rw [exact_eq]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  calc
    _≤(15*δ)*(2*(W*W))+(16*W)*δ := by
      exact add_le_add (mul_le_mul (power_error a1 αbound err) trueval (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul α4 hb (abs_nonneg _) (by norm_num)) rErr (abs_nonneg _) (by positivity))
    _≤ 256*δ*(W*W) := by
      nlinarith only [mul_nonneg pos (mul_nonneg (sub_nonneg.mpr one) (le_trans zero_le_one one)),mul_nonneg pos (mul_self_nonneg W)]
    _=1/(2:ℝ)^q := by dsimp [δ,k,digits,W];rw [pow_add,pow_add,two_mul b,pow_add];norm_num;field_simp

end MostLikelyDelaunay.HullMomentRounding
