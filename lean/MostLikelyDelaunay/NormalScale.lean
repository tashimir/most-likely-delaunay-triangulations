-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.NormalCDF
import Mathlib.Data.Nat.Size

namespace MostLikelyDelaunay.NormalScale
open NormalCDF MeasureTheory

def normBound (q : ℕ) := q.size+6
def approxPhi (T : ℚ→ℚ) (B : ℕ) (x : ℚ) : ℚ := 1/2+T x/(2*T B)

private theorem normalized_error {u v a z e : ℝ} (he : 0≤e) (tiny : e≤1/8)
    (abscissa : |u-v|≤e) (normalizer : |a-z|≤e) (range : |v|≤1/2)
    (tail : 1/2-e≤z) (upper : z≤1/2) :
    |u/(2*a)-v|≤6*e := by
  obtain ⟨an,ap⟩:=abs_le.mp normalizer
  have den : 1/2≤2*a := by linarith
  have den' : 0<2*a := by linarith
  have coeff : |1-2*a|≤4*e := abs_le.mpr ⟨by linarith,by linarith⟩
  have num : |u-v*(2*a)|≤3*e := calc
    _ = |(u-v)+v*(1-2*a)| := by ring_nf
    _ ≤ |u-v|+|v*(1-2*a)| := abs_add_le _ _
    _ ≤ e+(1/2)*(4*e) := by
      rw [abs_mul]
      exact add_le_add abscissa (mul_le_mul range coeff (abs_nonneg _) (by norm_num))
    _ = _ := by ring
  rw [div_sub' den'.ne',mul_comm (2*a) v,abs_div,abs_of_pos den']
  exact (div_le_iff₀ den').2 (num.trans (by nlinarith [mul_le_mul_of_nonneg_left den he]))

theorem tail {q : ℕ} (hq : 0<q) : 1-1/(128*(q:ℝ))≤phi (normBound q) := by
  have h:= (bracket (q.size+4) (by omega)).2
  have qpow : (q:ℝ)≤(2:ℝ)^q.size := by exact_mod_cast (Nat.lt_size_self q).le
  have s : 1/(8*(2:ℝ)^(q.size+4))≤1/(128*(q:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_add]
    norm_num
    linarith
  have B : (normBound q:ℝ)=((q.size+4:ℕ):ℝ)+2 := by simp [normBound];ring
  rw [B]
  linarith only [h,s]

theorem accurate {q : ℕ} (hq : 0<q) (T : ℚ→ℚ)
    (Terror : ∀ r : ℚ, |(r:ℝ)|≤normBound q →
      |(T r:ℝ)-area r|≤1/(128*(q:ℝ))) (r : ℚ) (hr : |(r:ℝ)|≤normBound q) :
    |(approxPhi T (normBound q) r:ℝ)-phi r|≤1/(16*(q:ℝ)) := by
  let B:=normBound q
  let e:ℝ:=1/(128*(q:ℝ))
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  have qone : (1:ℝ)≤q := by exact_mod_cast hq
  have tiny : e≤1/8 := by dsimp [e];apply one_div_le_one_div_of_le (by norm_num);linarith
  have scaled (u : ℚ) (hu : |(u:ℝ)|≤B) : |alpha*(T u:ℝ)-alpha*area u|≤e := by
    rw [←mul_sub,abs_mul,abs_of_pos alpha_range.1]
    calc
      _ ≤ 1 * |(T u:ℝ)-area u| := mul_le_mul_of_nonneg_right alpha_range.2 (abs_nonneg _)
      _ ≤ e := by simpa only [one_mul] using Terror u hu
  have pr : 0≤phi r ∧ phi r≤1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have pB : phi B≤1 := measureReal_le_one
  have f:=integral_formula r
  have fB:=integral_formula B
  have tB:=tail hq
  change 1-e≤phi B at tB
  have h := normalized_error (show 0≤e by dsimp [e];positivity) tiny (scaled r hr)
    (scaled B (by push_cast;exact abs_of_nonneg (Nat.cast_nonneg _) |>.le))
    (abs_le.mpr ⟨by linarith [pr.1],by linarith [pr.2]⟩)
    (by push_cast;linarith only [tB,fB]) (by push_cast;linarith only [pB,fB])
  have cancel : alpha*(T r:ℝ)/(2*(alpha*(T B:ℝ)))=(T r:ℝ)/(2*(T B:ℝ)) := by
    rw [show 2*(alpha*(T B:ℝ))=alpha*(2*(T B:ℝ)) by ring,mul_div_mul_left _ _ alpha_range.1.ne']
  rw [cancel] at h
  change |((approxPhi T B r:ℚ):ℝ)-phi r|≤_
  simp only [approxPhi,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat]
  rw [f,show 1/2+(T r:ℝ)/(2*(T B:ℝ))-(1/2+alpha*area r)=(T r:ℝ)/(2*(T B:ℝ))-alpha*area r by ring]
  exact h.trans (by dsimp [e];field_simp;linarith)

end MostLikelyDelaunay.NormalScale
