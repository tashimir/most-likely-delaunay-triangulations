-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ModalTransfer

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.Amplification

theorem strict_gap {c β n q P near bad witness : ℝ} {r : ℕ}
    (hc : 0<c) (hc' : c≤1) (hβ : 0<β) (hb : β≤1/2) (hp : 0<P)
    (repeat_count : Real.log (1/c)+4 ≤ (r:ℝ)*β)
    (tail : 64*n*q≤1) (rare : near≤c*P/8)
    (upper : bad≤Real.exp (64*n*q)*(1-β)^r*P+near)
    (lower : (1-4*n*q)*P-near≤witness) :
    bad<c*P/4 ∧ 13*P/16≤witness ∧ bad<c*witness := by
  have power : (1-β)^r ≤ Real.exp (-(r:ℝ)*β) := by
    rw [show -(r:ℝ)*β=(r:ℝ)*(-β) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg β) _
  have small : (8:ℝ)<Real.exp 3 := by
    have one := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
    have hp3 := pow_lt_pow_left₀ (by linarith only [one] : (2:ℝ)<Real.exp 1) (by norm_num : (0:ℝ)≤2) (by decide : 3≠0)
    rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    norm_num at hp3 ⊢
    exact hp3
  have less : Real.exp (-3)<1/8 := by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).2 small
  have combined : Real.exp (64*n*q)*(1-β)^r < c/8 := by
    calc
      _ ≤ Real.exp 1*Real.exp (-(r:ℝ)*β) :=
        mul_le_mul (Real.exp_le_exp.mpr tail) power (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      _ = Real.exp (1+ -(r:ℝ)*β) := (Real.exp_add ..).symm
      _ ≤ Real.exp (-Real.log (1/c)+(-3)) := Real.exp_le_exp.mpr (by linarith)
      _ = c*Real.exp (-3) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]; simp
      _ < _ := by simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left less hc
  have bad' := mul_lt_mul_of_pos_right combined hp
  have badbound : bad<c*P/4 := by linarith only [bad',rare,upper]
  have support := mul_le_mul_of_nonneg_right (by linarith only [tail] : (15:ℝ)/16≤1-4*n*q) hp.le
  have cp := mul_le_mul_of_nonneg_right hc' hp.le
  have wit : 13*P/16≤witness := by linarith only [cp,lower,support,rare]
  exact ⟨badbound,wit,badbound.trans (by nlinarith only [mul_le_mul_of_nonneg_left wit hc.le,mul_pos hc hp])⟩

noncomputable def repetitions (c β : ℝ) : ℕ :=
  ⌈((⌈Real.log (1/c)/Real.log 2⌉₊:ℝ)+4)/β⌉₊

theorem repetitions_suffice {c β : ℝ} (hc : 0<c) (hc' : c≤1) (hb : 0<β) :
    Real.log (1/c)+4 ≤ (repetitions c β:ℝ)*β := by
  have hlog : 0≤Real.log (1/c) := Real.log_nonneg ((le_div_iff₀ hc).2 (by linarith))
  have low : 0<Real.log 2 := Real.log_pos (by norm_num)
  have high : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have binary : Real.log (1/c)≤Real.log (1/c)/Real.log 2 :=
    (le_div_iff₀ low).2 (by nlinarith only [mul_le_mul_of_nonneg_left high hlog])
  have top := (div_le_iff₀ hb).1 (Nat.le_ceil (((⌈Real.log (1/c)/Real.log 2⌉₊:ℝ)+4)/β))
  exact le_trans (by linarith only [binary.trans (Nat.le_ceil _)]) top

end MostLikelyDelaunay.Amplification
