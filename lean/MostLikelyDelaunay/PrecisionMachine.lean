-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.PrecisionFormula
import MostLikelyDelaunay.PrecisionLog
import MostLikelyDelaunay.ScheduleHeader

namespace MostLikelyDelaunay.PrecisionMachine
open WordMachine FaceCost CompileUnary CompileStructural CompileCutoff
open SingleSchedule ParamArithmetic ParamBinary ScheduleParams
open scoped ParamArithmetic

def pair2 := prod tally tally
def triple := prod tally pair2
def four := prod tally triple
def five := prod tally four
def input : Encoding Input := prod tally five

def budgetN : Native input tally budget := first tally five
def cellN : Native input tally cells := left (second tally five)
def siteN : Native input tally sites := left (right (second tally five))
def bitN : Native input tally bits := left (right (right (second tally five)))
def capN : Native input tally cap := left (right (right (right (second tally five))))
def depthN : Native input tally depth := right (right (right (right (second tally five))))

private def lc : Code ℕ ℕ := Code.primitive (Nat.clog 2) 1 (by
  intro n
  have h : Nat.clog 2 n≤n := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 Nat.lt_two_pow_self.le
  change Nat.clog 2 n+1≤1*(n+1+1);omega)

private def logN : Native tally tally lc := ⟨PrecisionLog.machine,PrecisionLog.exact⟩

private def factor (F : Constants) := times (fixed input tally (16*F.density)) cellN

def inv (F : Constants) : Native input tally (Code.compose inverseLog (tau F)) := by
  let z:=factor F
  let yes_:=plusCode (plusCode (compose logN z) cellN) depthN
  let positive:=leCode (fixed input tally 1) z
  let alg:=ScheduleMachine.branch positive yes_ (fixed input tally 0)
  refine ⟨alg.machine,?_⟩
  rintro ⟨m,M,n,B,b,H⟩
  rw [alg.correct]
  change tally (if decide (1≤16*F.density*M) then Nat.clog 2 (16*F.density*M)+M+H else 0) =
    tally (inverseLog.val ((tau F).val (m,M,n,B,b,H)))
  rw [PrecisionFormula.exact_log]
  by_cases empty : 16*F.density*M=0
  · simp [empty]
  · simp [empty,show 1≤16*F.density*M by omega]

def exponent (F : Constants) : Native input tally (NumericFinish.exponent F) :=
  let B:=times (fixed input tally 100) (plusCode bitN (fixed input tally 1))
  let BR:=plusCode (compose (ScheduleHeader.tailIndex F) (pair budgetN siteN)) (fixed input tally 2)
  let BT:=plusCode (plusCode capN (inv F)) (fixed input tally 1)
  plusCode (plusCode (plusCode (plusCode (plusCode B B) BR) BR) BT) (fixed input tally 10)

theorem exact_precision (F : Constants) (i : Input) :
    (execute (exponent F).machine (input i) []).val=tally ((NumericFinish.exponent F).val i) :=
  (exponent F).correct i

theorem bit_cost (F : Constants) : ∃ C d : ℕ,∀ i : Input,
    (execute (exponent F).machine (input i) []).val.length+(execute (exponent F).machine (input i) []).cost
      ≤ C*((input i).length+1)^d := by
  obtain ⟨C,d,h⟩:=cost (exponent F).machine
  exact ⟨C,d,fun i=>by simpa using h (input i) []⟩

end MostLikelyDelaunay.PrecisionMachine
