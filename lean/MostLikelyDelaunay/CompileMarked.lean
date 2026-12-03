-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.CompileStructural
import MostLikelyDelaunay.RepeatedMachine
import MostLikelyDelaunay.QueryWriter

namespace MostLikelyDelaunay.CompileMarked
open WordMachine CompileStructural
open GridCurves
open GeometryFieldCost (Mark)
open RepeatedMachine (Early)

def fieldsInput (sites : Encoding (List Point)) (marks : Encoding (List Mark))
    (rat : Encoding ℚ) := prod sites (prod marks rat)

def jitterInput (sites : Encoding (List Point)) (rat : Encoding ℚ) :=
  prod sites (prod rat rat)

def markedInput (sites : Encoding (List Point)) (marks : Encoding (List Mark))
    (rat : Encoding ℚ) := prod (fieldsInput sites marks rat) rat

def marked {sites : Encoding (List Point)} {marks : Encoding (List Mark)} {rat : Encoding ℚ}
    (field : Native (fieldsInput sites marks rat) sites GeometryFieldCost.code)
    (jitter : Native (jitterInput sites rat) QueryWriter.coordList StabilityJitterBits.code) :
    Native (markedInput sites marks rat) QueryWriter.coordList GeometryMarkedProgram.program :=
  let args := first (fieldsInput sites marks rat) rat
  let tolerance := second (fieldsInput sites marks rat) rat
  compose jitter (pair (compose field args) (pair (right (right args)) tolerance))

theorem coordinates {sites : Encoding (List Point)} {marks : Encoding (List Mark)} {rat : Encoding ℚ}
    (field : Native (fieldsInput sites marks rat) sites GeometryFieldCost.code)
    (jitter : Native (jitterInput sites rat) QueryWriter.coordList StabilityJitterBits.code)
    (F : SingleSchedule.Constants) (e : Early) :
    (execute (marked field jitter).machine
      (markedInput sites marks rat (RepeatedMachine.finalInput e
        (RepeatedMachine.parameters F e).val (RepeatedMachine.tables e).val.2)) []).val =
      QueryWriter.coordList (RepeatedMachine.finish F e).val.1 :=
  (marked field jitter).correct _

end MostLikelyDelaunay.CompileMarked
