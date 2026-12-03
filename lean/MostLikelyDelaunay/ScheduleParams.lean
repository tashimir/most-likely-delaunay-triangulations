-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.RepeatedSchedule
import MostLikelyDelaunay.ParamFinal

namespace MostLikelyDelaunay.ScheduleParams
open ParamArithmetic ParamSchedule ParamBinary RepeatedSchedule
open SingleSchedule FaceCost FaceCost.Code
open scoped ParamArithmetic

abbrev Input := ℕ×ℕ×ℕ×ℕ×ℕ×ℕ
def budget : Code Input ℕ := fstC
def cells : Code Input ℕ := left sndC
def sites : Code Input ℕ := left (right sndC)
def bits : Code Input ℕ := left (right (right sndC))
def cap : Code Input ℕ := left (right (right (right sndC)))
def depth : Code Input ℕ := right (right (right (right sndC)))

def tolerance (F : Constants) (M H : ℕ) : ℚ := target H/(16*(F.density:ℚ)*M*2^M)
def cutoff (F : Constants) (m n : ℕ) : ℕ :=
  StabilityTuning.index F.tailC F.tailPower (Suitable.threshold F.c F.d F.K m) n

def tau (F : Constants) : Code Input ℚ :=
  let M:=compose natRat cells
  let den:=mul (mul (constC (16*(F.density:ℚ))) M) (compose (rationalPower 2) cells)
  divQ (compose (rationalPower (1/2)) depth) den

def sIndex (F : Constants) := compose (indexCode F) (pair budget sites)

def sig (F : Constants) : Code Input ℚ :=
  let B:=mulN (constC 100) (addN bits (constC 1))
  let BR:=addN (sIndex F) (constC 2)
  let BT:=addN (addN cap (compose inverseLog (tau F))) (constC 1)
  let E:=addN (addN (addN (addN (addN B B) BR) BR) BT) (constC 10)
  compose (rationalPower (1/2)) E

def process (F : Constants) := pair (sig F) (tau F)

theorem target_positive (H : ℕ) : 0<target H := by unfold target; positivity

theorem target_half {H : ℕ} (depth_pos : 0<H) : target H≤1/2 := by
  have power : (2:ℚ)^1≤(2:ℚ)^H:=pow_le_pow_right₀ (by norm_num) depth_pos
  rw [pow_one] at power
  exact one_div_le_one_div_of_le (by norm_num) power

private theorem tau_at (F : Constants) (m M n B b H : ℕ) :
    (tau F).val (m,M,n,B,b,H)=tolerance F M H := by
  change (rationalPower (1/2)).val H / (16*(F.density:ℚ)*M*(rationalPower 2).val M)=_
  simp only [rationalPower_val,tolerance,target,div_pow,one_pow]

private theorem sig_at (F : Constants) (m M n B b H : ℕ) :
    let i : Input := (m,M,n,B,b,H)
    (sig F).val i=StabilityPrecision.dyadic B ((sIndex F).val i+2)
      (WorkingPrecision.bits b ((tau F).val i)) := by
  intro i
  let u:=100*(B+1)
  change (rationalPower (1/2)).val (u+u+((sIndex F).val i+2)+((sIndex F).val i+2)+
     (b+Nat.clog 2 (RationalClearance.height ((tau F).val i)⁻¹)+1)+10)=_
  rw [rationalPower_val]
  change (1/2:ℚ)^_ = 1/2^_
  rw [div_pow,one_pow];rfl

theorem correct (F : Constants) (m M n B b H : ℕ) (hg : 0<F.tailPower)
    (hn : 0<n) (hb : 0<Suitable.threshold F.c F.d F.K m) :
    (process F).val (m,M,n,B,b,H)=
    (StabilityPrecision.dyadic B (cutoff F m n+2) (WorkingPrecision.bits b (tolerance F M H)), tolerance F M H) := by
  let i : Input := (m,M,n,B,b,H)
  have s : (sIndex F).val i=cutoff F m n:=index_exact F hg m n hn hb
  change ((sig F).val i,(tau F).val i)=_
  rw [sig_at,s,tau_at]

theorem cost (F : Constants) : ∃ A d : ℕ,∀ m M n B b H,
    width ((process F).val (m,M,n,B,b,H))+(process F).cost (m,M,n,B,b,H)≤A*(m+M+n+B+b+H+12)^d := by
  obtain ⟨A,d,h⟩:=(process F).cap.power
  refine ⟨A,d,fun m M n B b H=>?_⟩
  let i : Input:=(m,M,n,B,b,H)
  exact ((process F).valid i).trans ((h (width i)).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (by change m+1+(M+1+(n+1+(B+1+(b+1+(H+1)+1)+1)+1)+1)+1+1≤_;omega) d)))

theorem budgets {m n M H : ℕ} {F : Constants}
    (ν : MeasureTheory.Measure ℂ) (hg : 0<F.tailPower) (dpos : 0<F.density)
    (hb : 0<Suitable.threshold F.c F.d F.K m)
    (hclip : Suitable.threshold F.c F.d F.K m≤1/2) (hn : 0<n) (hM : 0<M)
    (tail : ∀ j : ℕ,1≤j → ν.real {x | (2:ℝ)^j<‖x‖}≤F.tailC/(j:ℝ)^(F.tailPower:ℝ)) :
    64*(n:ℝ)*ν.real (SingleSchedule.large (cutoff F m n))≤1 ∧
    0<tolerance F M H ∧ tolerance F M H≤1 ∧
    2*(F.density:ℝ)*M*(tolerance F M H:ℝ)=(target H:ℝ)/(8*2^M) := by
  have guard:=(StabilityTuning.index_spec ν norm F.tailC hg hb n hn tail).2.1
  have small : (Suitable.threshold F.c F.d F.K m:ℝ)≤1/2 := by
    calc _≤((1/2:ℚ):ℝ):=by exact_mod_cast hclip
         _=_:=by norm_num
  have mass : 0≤ν.real (SingleSchedule.large (cutoff F m n)) := ENNReal.toReal_nonneg
  change 256*(n:ℝ)*ν.real (SingleSchedule.large (cutoff F m n))≤_ at guard
  have g : (1:ℚ)≤F.density:=by exact_mod_cast dpos
  have gm : (1:ℚ)≤M:=by exact_mod_cast hM
  have num := target_positive H
  have dz : (1:ℚ)≤16*F.density*M*2^M:=one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) g) gm) (one_le_pow₀ (by norm_num))
  have num_le : target H≤1:=by unfold target; exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  refine ⟨by linarith only [guard,small,mul_nonneg (Nat.cast_nonneg n) mass],
    div_pos num (zero_lt_one.trans_le dz),(div_le_one (zero_lt_one.trans_le dz)).2 (num_le.trans dz),?_⟩
  unfold tolerance
  push_cast
  have hd : (F.density:ℝ)≠0:=by exact_mod_cast dpos.ne'
  have hm : (M:ℝ)≠0:=by exact_mod_cast hM.ne'
  field_simp
  ring

end MostLikelyDelaunay.ScheduleParams
