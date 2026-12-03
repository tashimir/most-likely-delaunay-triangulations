-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.PrecisionMachine
import MostLikelyDelaunay.CompileRowBits

namespace MostLikelyDelaunay.PrecisionDyadic
open WordMachine GraphScan QueryWriter QueryDigits
open scoped ParamArithmetic
open CompileUnary (tally)
open TMRegisterScan (record)

private theorem digits (e : ℕ) : binary (2^e)=List.replicate e false++[true] := by
  have bits (d : ℕ) : (2^d).bits=List.replicate d false++[true] := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ,Nat.mul_comm,←Nat.bit_false_apply,Nat.bits_append_bit _ _ (by
        intro z; exact (Nat.ne_of_gt (pow_pos (by decide : 0<2) _) z).elim),ih,List.replicate_succ]
      rfl
  rw [NumericWire.binary_padded,bits]
  cases e <;> rfl

private def shifted : Pass 0 where
  move _ _ := (0,some false)
  finish _ := some true

private theorem shifts (e : ℕ) : scan shifted 0 (tally e)=List.replicate e false++[true] := by
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg (false :: ·) ih

private def signAndOne : Word := false :: record (binary 1)

def writer : Machine :=
  let denominator := Compose.machine (GraphScan.machine shifted) CompilePair.join
  let fields := CompileFirst.binary (EmptyMachine.fixed signAndOne) denominator CompilePair.join
  Compose.machine fields (GraphScan.machine (CompileLists.unpackPass true))

theorem exact_writer (e : ℕ) : (execute writer (tally e) []).val=signedInput ((1/2:ℚ)^e) := by
  rw [writer,Compose.exact_result,CompileFirst.run_binary,EmptyMachine.fixed_ok,
    Compose.exact_result,execute_scan shifted,shifts,←digits,CompilePair.join_ok,
    CompilePair.join_ok,CompileLists.append_exact]
  simp only [CompilePair.pairWord,List.append_nil,signedInput,Rat.num_pow,Rat.den_pow,
    one_div,Rat.inv_ofNat_num,Rat.inv_ofNat_den,one_pow]
  rfl

def machine (F : SingleSchedule.Constants) :=
  Compose.machine (PrecisionMachine.exponent F).machine writer

theorem exact (F : SingleSchedule.Constants) (i : ScheduleParams.Input) :
    (execute (machine F) (PrecisionMachine.input i) []).val=signedInput ((ScheduleParams.sig F).val i) := by
  rw [machine,Compose.exact_result,PrecisionMachine.exact_precision,exact_writer,
    NumericFinish.sig_eq]

end MostLikelyDelaunay.PrecisionDyadic
