-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.SiteLookup
import MostLikelyDelaunay.SiteFractions
import MostLikelyDelaunay.PrecisionTolerance

namespace MostLikelyDelaunay.SiteRead
open WordMachine QueryWriter QueryDigits BuildCircuit LayoutCode
open CompileUnary (flag)
open BinaryOps SiteFractions
open scoped ParamArithmetic
open CompilePair (pairWord)
open TMRegisterScan (record)

private def dropTag : GraphScan.Pass 1 where
  move q b:=(1,if q=0 then none else some b)
  finish _:=none

private theorem skip (s : Bool) (w : Word) : GraphScan.scan dropTag 0 (s::w)=w := by
  change GraphScan.scan dropTag 1 w=w
  induction w with
  | nil=>rfl
  | cons b bs ih=>exact congrArg (b::·) ih

private def signM := Catalogue.machine (.node [false] (.leaf [false]) (.leaf [true]))
private theorem signBit (s : Bool) (w : Word) : (execute signM (s::w) []).val=flag s := by
  rw [signM,Catalogue.exact_table];cases s <;> rfl

def fraction (q : ℚ) : Frac :=
  let n:=N.mk q.num.natAbs
  let z:=N.mk 0
  ((if q.num<0 then (z,n) else (n,z)),N.mk q.den)

theorem reads (q : ℚ) : proper (fraction q) ∧ val (fraction q)=q := by
  constructor
  · exact q.den_nz
  · apply Eq.trans _ q.num_div_den
    unfold val fraction
    split <;> rename_i h
    · have hq:(q.num:ℚ)<0 := by exact_mod_cast h
      simp only [Nat.cast_zero,zero_sub,Nat.cast_natAbs,Int.cast_abs,abs_of_neg hq,neg_neg]
    · have hq:(0:ℚ)≤q.num := by exact_mod_cast le_of_not_gt h
      simp only [Nat.cast_zero,sub_zero,Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hq]

private def stripZero : Wire :=
  let zero:=input.apply (EmptyMachine.fixed [])
  input.test (input.apply (EmptyMachine.fixed [false])) zero input

private theorem digits (n : ℕ) : stripZero.val (binary n)=n.bits := by
  simp only [stripZero,val_test,val_apply,val_input,EmptyMachine.fixed_ok,NumericWire.binary_padded]
  cases e:n.bits with
  | nil=>rfl
  | cons b bs=>
    have h:b::bs ≠ [false] := by
      intro eq
      have hv:=PackedAdd.read_bits n
      rw [e,eq] at hv
      have z:0=n:=hv
      subst n;contradiction
    simp [NumericWire.padded,h]

private def nums := input.apply (GraphScan.machine dropTag)
private def chooseSign :=
  let n:=nums.L.apply stripZero.machine
  let zero:=input.apply (EmptyMachine.fixed [])
  CompileSelect.choose signM (zero.pair n).machine (n.pair zero).machine

def reader := PrecisionWords.mk chooseSign (nums.R.L.apply stripZero.machine).machine

theorem exact (q : ℚ) : (execute reader (signedInput q) []).val=enc (fraction q) := by
  let bits:=pairWord (binary q.num.natAbs) (record (binary q.den))
  have parsed : nums.val (signedInput q)=bits := by
    rw [nums,val_apply,val_input,GraphScan.execute_scan];exact skip _ _
  have d : part true (record (binary q.den))=binary q.den := by
    simpa [pairWord] using proj true (binary q.den) []
  have s:(execute signM (signedInput q) []).val=flag (decide (q.num<0)) := signBit _ _
  unfold reader chooseSign
  rw [PrecisionWords.mk_ok,CompileSelect.selected _ _ _ _ _ s]
  split <;> rename_i h
  all_goals simp only [Wire.correct,val_pair,val_apply,val_input,Wire.L,Wire.R,val_side,parsed,bits,proj,
    Bool.false_eq_true,ite_true,ite_false,d,EmptyMachine.fixed_ok,digits,fraction]
  · simp only [decide_eq_true_eq] at h
    rw [ite_eq_left h];rfl
  · simp only [decide_eq_true_eq] at h
    rw [ite_eq_right h];rfl

def scale (F : SingleSchedule.Constants) := Compose.machine (PrecisionDyadic.machine F) reader
def tolerance (F : SingleSchedule.Constants) := Compose.machine (PrecisionTolerance.machine F) reader

theorem scheduled_scale (F : SingleSchedule.Constants) (i : ScheduleParams.Input) :
    (execute (scale F) (PrecisionMachine.input i) []).val=enc (fraction ((ScheduleParams.sig F).val i)) := by
  rw [scale,Compose.exact_result,PrecisionDyadic.exact,exact]
theorem scheduled_tolerance (F : SingleSchedule.Constants) (i : ScheduleParams.Input) :
    (execute (tolerance F) (PrecisionMachine.input i) []).val=enc (fraction ((ScheduleParams.tau F).val i)) := by
  rw [tolerance,Compose.exact_result,PrecisionTolerance.exact,exact]

end MostLikelyDelaunay.SiteRead
