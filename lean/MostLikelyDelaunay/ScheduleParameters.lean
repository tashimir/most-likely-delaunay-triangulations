-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ScheduleMachine

namespace MostLikelyDelaunay.ScheduleParameters
open WordMachine CompileStructural CompileUnary CompileCutoff
open SingleSchedule ParamSchedule ScheduleMachine ScheduleFront
open scoped ParamArithmetic

def args (F : Constants) := pair (fixed tally tally F.c.num.natAbs)
    (times (fixed tally tally (2*F.c.den)) (coarseN F))

def cap (F : Constants) (cut : Native fraction tally
    (ParamCutoff.code 3 F.a F.exponent.num.natAbs F.exponent.den)) :
    Native tally tally (capCode F) := compose cut (args F)

def headerWord (h : Header) : Word := CompilePair.pairWord (fraction (h.m,h.cap)) (fraction (h.h,h.reps))

def fromBudget (F : Constants) (k : ℕ) (capN : Native tally tally (capCode F)) :=
  let limits:=pair (identity tally) capN
  pair limits (compose (planN F k) limits)

def machine (F : Constants) (k : ℕ) (capN : Native tally tally (capCode F)) :=
    Compose.machine PolynomialBudget.machine (fromBudget F k capN).machine

theorem header_run (F : Constants) (k : ℕ) (capN : Native tally tally (capCode F))
    (w : Word) (deg : SingleConstruction.Degree (ClassesEncoding.decode w).val.1) :
    (execute (machine F k capN) w []).val=headerWord (run F k (ClassesEncoding.decode w).val.1).val := by
  let raw := (ClassesEncoding.decode w).val.1
  let m := Suitable.budget raw
  have front : (ParamFront.run F raw).val=(m,(capCode F).val m) := by
    obtain ⟨a,_⟩:=GridSparseLabelBits.compressed raw
    change (ParamFront.program F).val ((GridSparseLabelBits.compress raw).val.1.length,raw.length)=_
    rw [a]
    have eb : ParamFront.budget.val ((GridSparseLabels.names raw).length,raw.length)=m := by
      change 96643*(ParamArithmetic.powN _ 3).val ((GridSparseLabels.names raw).length,raw.length)+raw.length+1=_
      rw [ParamArithmetic.powN_val]
      dsimp [m,Suitable.budget]
      rw [(GridSparsePipeline.input_fits raw).2.2]
      rfl
    exact congrArg (fun y=>(y,(capCode F).val y)) eb
  rw [machine,Compose.exact_result,PolynomialBudget.budget w deg]
  change (execute _ (tally m) []).val=headerWord (run F k raw).val
  rw [(fromBudget F k capN).correct]
  simp only [run,front]
  rfl

end MostLikelyDelaunay.ScheduleParameters
