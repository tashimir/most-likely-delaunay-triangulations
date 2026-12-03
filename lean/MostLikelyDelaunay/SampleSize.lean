-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SamplingMaximum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

namespace MostLikelyDelaunay.SampleSize

def confidence (δ : ℚ) := Nat.clog 2 ⌈2/δ⌉₊
def draws (ε δ : ℚ) := ⌈32/ε^2⌉₊ * confidence δ
def indexBits (n : ℕ) (ε : ℚ) := Nat.clog 2 ⌈4*(n:ℚ)^4/ε⌉₊
def bins (n : ℕ) (ε : ℚ) := 2^(indexBits n ε)

theorem confidence_spec (δ : ℚ) (b : ℕ) : confidence δ ≤ b ↔ 2/δ ≤ (2:ℚ)^b := by
  rw [confidence,Nat.clog_le_iff_le_pow (by decide : 1<2),Nat.ceil_le]
  norm_cast

theorem confidence_exact {δ : ℚ} (hd : 0<δ) :
    confidence δ = ⌈Real.log (2/(δ:ℝ)) / Real.log 2⌉₊ := by
  have d : 0<(δ:ℝ) := by exact_mod_cast hd
  have base : 0<Real.log 2 := Real.log_pos (by norm_num)
  have criterion (b : ℕ) : 2/δ ≤ (2:ℚ)^b ↔ Real.log (2/(δ:ℝ))/Real.log 2 ≤ b := by
    rw [div_le_iff₀ base,←Real.log_pow]
    have pos : 0<(2:ℝ)^b := by positivity
    rw [Real.log_le_log_iff (by positivity) pos]
    exact_mod_cast Iff.rfl
  exact Nat.le_antisymm ((confidence_spec ..).2 ((criterion _).2 (Nat.le_ceil _)))
    (Nat.ceil_le.2 ((criterion _).1 ((confidence_spec ..).1 le_rfl)))

theorem precision_exact (ε : ℚ) : ⌈32/ε^2⌉₊=⌈32/(ε:ℝ)^2⌉₊ := by
  rw [show 32/(ε:ℝ)^2=((32/ε^2:ℚ):ℝ) by push_cast; rfl,←Int.ceil_toNat,←Int.ceil_toNat,Rat.ceil_cast]

theorem draws_exact {ε δ : ℚ} (hd : 0<δ) :
    draws ε δ = ⌈32/(ε:ℝ)^2⌉₊ * ⌈Real.log (2/(δ:ℝ))/Real.log 2⌉₊ := by
  unfold draws
  rw [confidence_exact hd]
  rw [precision_exact]

theorem confidence_two {δ : ℚ} (hd : 0<δ) (small : δ<1) : 2≤confidence δ := by
  by_contra! low
  have bound := (confidence_spec δ 1).1 (by omega)
  rw [pow_one,div_le_iff₀ hd] at bound
  linarith

theorem scale_lower {ε δ : ℚ} (he : 0<ε) :
    32*(confidence δ:ℝ) ≤ (draws ε δ:ℝ)*(ε:ℝ)^2 := by
  have e : (0:ℝ)<ε := by exact_mod_cast he
  have size : 32/(ε:ℝ)^2 ≤ (⌈32/ε^2⌉₊:ℝ) := by rw [precision_exact]; exact Nat.le_ceil _
  have h:=mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos e)).1 size) (show 0≤(confidence δ:ℝ) by positivity)
  unfold draws
  push_cast
  linarith only [h,show (⌈32/ε^2⌉₊:ℝ)*(ε:ℝ)^2*confidence δ = (⌈32/ε^2⌉₊:ℝ)*confidence δ*(ε:ℝ)^2 by ring]

theorem bias_budget {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) (small : δ<1) :
    64≤(draws ε δ:ℝ)*(ε:ℝ)^2 := by
  have h : 2≤(confidence δ:ℝ) := by exact_mod_cast confidence_two hd small
  linarith only [scale_lower (δ:=δ) he,h]

theorem mean_room {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) (small : δ<1) :
    Real.sqrt (1/(draws ε δ:ℝ))≤(ε:ℝ)/8 := by
  have e : (0:ℝ)<ε := by exact_mod_cast he
  have cap:=bias_budget he hd small
  have n : 0<(draws ε δ:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (ε:ℝ))]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,(div_le_iff₀ n).2 ?_⟩
  nlinarith only [cap]

theorem tail_budget {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) :
    Real.exp (-((draws ε δ:ℝ)*(ε:ℝ)^2/32)) ≤ (δ:ℝ)/2 := by
  have d : (0:ℝ)<δ := by exact_mod_cast hd
  have room : Real.log (2/(δ:ℝ)) ≤ (confidence δ:ℝ)*Real.log 2 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mp
    rw [confidence_exact hd]
    exact Nat.le_ceil _
  have logtwo : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have bound:=mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg (confidence δ) (α:=ℝ))
  rw [←Real.exp_log (show 0<(δ:ℝ)/2 by positivity),Real.exp_le_exp]
  rw [Real.log_div d.ne' (by norm_num)]
  rw [Real.log_div (by norm_num) d.ne'] at room
  linarith only [room,bound,scale_lower (δ:=δ) he]

theorem bins_spec (n : ℕ) (ε : ℚ) (b : ℕ) :
    indexBits n ε≤b ↔ 4*(n:ℚ)^4/ε ≤ (2:ℚ)^b := by
  rw [indexBits,Nat.clog_le_iff_le_pow (by decide : 1<2),Nat.ceil_le]
  norm_cast

theorem rounding_budget (n : ℕ) {ε : ℚ} (he : 0<ε) :
    (n:ℝ)^4/(bins n ε:ℝ) ≤ (ε:ℝ)/4 := by
  have pow : 0 < bins n ε := Nat.two_pow_pos _
  have h:= (div_le_iff₀ he).1 ((bins_spec n ε (indexBits n ε)).1 le_rfl)
  have here : 4*(n:ℝ)^4 ≤ (bins n ε:ℝ)*(ε:ℝ) := by unfold bins;exact_mod_cast h
  apply (div_le_iff₀ (by exact_mod_cast pow : (0:ℝ)<bins n ε)).2
  nlinarith only [here]

end MostLikelyDelaunay.SampleSize
