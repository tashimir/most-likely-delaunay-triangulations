-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ScheduleParameters
import MostLikelyDelaunay.CompileCutoffResult

namespace MostLikelyDelaunay.ScheduleHeader
open WordMachine CompileStructural CompileUnary CompileCutoff
open scoped ParamArithmetic
open SingleSchedule ParamSchedule ScheduleParameters

def nativeCap (F : Constants) := cap F
    (CompileCutoffResult.native 3 F.a F.exponent.num.natAbs F.exponent.den)

def machine (F : Constants) (d : ℕ) := ScheduleParameters.machine F d (nativeCap F)

theorem exact_header (F : Constants) (d : ℕ) (w : Word)
    (deg : SingleConstruction.Degree (ClassesEncoding.decode w).val.1) :
    (execute (machine F d) w []).val=headerWord (ScheduleFront.run F d (ClassesEncoding.decode w).val.1).val :=
  header_run F d (nativeCap F) w deg

theorem bit_polynomial (F : Constants) (d : ℕ) :
    ∃ a k : ℕ,∀ w, SingleConstruction.Degree (ClassesEncoding.decode w).val.1 →
      (execute (machine F d) w []).val=headerWord (ScheduleFront.run F d (ClassesEncoding.decode w).val.1).val ∧
      (execute (machine F d) w []).val.length+(execute (machine F d) w []).cost≤a*(w.length+1)^k := by
  obtain ⟨a,k,h⟩:=WordMachine.cost (machine F d)
  exact ⟨a,k,fun w hdeg=>⟨exact_header F d w hdeg,by simpa using h w []⟩⟩

def tailIndex (F : Constants) : Native fraction tally (indexCode F) :=
  let uv:=compose (ScheduleMachine.marginN F) (first tally tally)
  compose (CompileCutoffResult.native 1 F.tailC F.tailPower.num.natAbs F.tailPower.den)
    (pair (left uv) (times (times (right uv) (fixed fraction tally 256)) (second tally tally)))

theorem exact_tail (F : Constants) (m n : ℕ) :
    (execute (tailIndex F).machine (fraction (m,n)) []).val=tally ((indexCode F).val (m,n)) :=
  (tailIndex F).correct _

end MostLikelyDelaunay.ScheduleHeader
