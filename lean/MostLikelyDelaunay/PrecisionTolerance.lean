-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.PrecisionDyadic
import MostLikelyDelaunay.PrecisionWords

namespace MostLikelyDelaunay.PrecisionTolerance
open WordMachine GraphScan QueryWriter QueryDigits
open CompileUnary CompileStructural CompileCutoff
open SingleSchedule ScheduleParams PrecisionMachine PrecisionWords
open scoped ParamArithmetic

private theorem digits_pos (k : ℕ) (hk : 0<k) : binary k=k.bits := by
  rw [NumericWire.binary_padded]
  cases h : k.bits with
  | nil =>
    have H:=Nat.size_eq_bits_len k
    rw [h] at H
    have h0 : k.size=0 := by simpa only [List.length_nil] using H.symm
    have := Nat.lt_size.mpr (Nat.log2_self_le hk.ne')
    omega
  | cons b bs => rfl

private theorem shift_digits (k e : ℕ) (hk : 0<k) :
    binary (k*2^e)=List.replicate e false++binary k := by
  induction e with
  | zero => simp
  | succ e ih =>
    have pos : 0<k*2^e := Nat.mul_pos hk (by positivity)
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_comm (k*2^e),←Nat.bit_false_apply,
      digits_pos _ (by rw [Nat.bit_false_apply];omega),
      Nat.bits_append_bit _ _ (by intro h;omega),←digits_pos _ pos,ih,List.replicate_succ]
    rfl

private def zeros : Pass 0 where
  move _ _ := (0,some false)
  finish _ := none

private theorem zeros_ok (x : ℕ) : scan zeros 0 (tally x)=List.replicate x false := by
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg (false :: ·) ih

private def base (F : Constants) := times (fixed input tally (16*F.density)) cellN
private def depthSum := plusCode cellN depthN
private def digitsOf (F : Constants) := Compose.machine (base F).machine PrecisionBinary.machine
private def padding := Compose.machine depthSum.machine (GraphScan.machine zeros)
private def prefixWord : Word := false :: TMRegisterScan.record (binary 1)
private def positive (F : Constants) := cat (EmptyMachine.fixed prefixWord) (recWord (cat padding (digitsOf F)))
private def check (F : Constants) := leCode (fixed input tally 1) (base F)

def machine (F : Constants) := CompileSelect.choose (check F).machine (positive F) (EmptyMachine.fixed (signedInput 0))

theorem exact (F : Constants) (i : Input) :
    (execute (machine F) (input i) []).val=signedInput ((tau F).val i) := by
  obtain ⟨m,M,n,B,b,H⟩:=i
  let i : Input := (m,M,n,B,b,H)
  let k:=16*F.density*M
  have chk : (execute (check F).machine (input i) []).val=flag (decide (1≤k)) := (check F).correct i
  have eqt : (tau F).val i = ((k*2^(M+H):ℕ):ℚ)⁻¹ := by
    simpa only [inv_inv] using congrArg Inv.inv (PrecisionFormula.inverse_tolerance F m M n B b H)
  change (execute (machine F) (input i) []).val=signedInput ((tau F).val i)
  rw [machine,CompileSelect.selected _ _ _ _ _ chk,eqt]
  by_cases hk : 0<k
  · rw [ite_eq_left (decide_eq_true (show 1≤k by omega)),
      positive,cat_ok,EmptyMachine.fixed_ok,rec_ok,cat_ok,padding,Compose.exact_result,
      depthSum.correct,execute_scan zeros,digitsOf,Compose.exact_result,(base F).correct]
    change prefixWord++TMRegisterScan.record (scan zeros 0 (tally (M+H))++
        (execute PrecisionBinary.machine (tally k) []).val)=_
    rw [zeros_ok,PrecisionBinary.exact,←shift_digits _ _ hk]
    have nz : 0<k*2^(M+H) := Nat.mul_pos hk (by positivity)
    have sg : Int.sign ((k*2^(M+H) : ℕ):ℤ)=1 := Int.sign_eq_one_iff_pos.mpr (by exact_mod_cast nz)
    simp only [signedInput,Rat.inv_natCast_num,sg,Rat.inv_natCast_den,nz.ne',↓reduceIte]
    rfl
  · have z : k=0 := by omega
    simp [z,EmptyMachine.fixed_ok]

def native (F : Constants) : Native input signedInput (tau F) := ⟨machine F, exact F⟩

def parameters (F : Constants) : Native input (prod signedInput signedInput) (process F) :=
  pair (⟨PrecisionDyadic.machine F,PrecisionDyadic.exact F⟩ : Native input signedInput (sig F)) (native F)

theorem parameters_ok (F : Constants) (i : Input) :
    (execute (parameters F).machine (input i) []).val = (prod signedInput signedInput) ((process F).val i) :=
  (parameters F).correct i

end MostLikelyDelaunay.PrecisionTolerance
