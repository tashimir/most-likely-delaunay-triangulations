-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PrecisionDyadic
import MostLikelyDelaunay.PrecisionWords
import MostLikelyDelaunay.NumericInput

namespace MostLikelyDelaunay.PrecisionSite
open WordMachine GraphScan QueryWriter CompilePair
open CompileUnary (tally)
open PrecisionWords CompileLists
open CompileRowBits (point)
open GridCurves GenericCentres

private def ePart := GraphScan.machine (project true)
private def coords := GraphScan.machine (project false)
private def coord (side : Bool) := get side coords
private def pre (side : Bool) := cat ePart (cat (EmptyMachine.fixed [false]) (coord side))
private def scale (side : Bool) := Compose.machine (pre side)
  (TMTable.compile NumericInput.program.control 31)

private theorem scale_ok (side : Bool) (e : ℕ) (p : Point) :
    (execute (scale side) (pairWord (tally e) (point p)) []).val =
      signedInput ((if side then p.1 else p.2)*2^e) := by
  rw [scale,Compose.exact_result,pre,cat_ok,cat_ok,EmptyMachine.fixed_ok]
  rw [ePart,project_ok,coord,get_ok side coords _ (signedInput p.1) (signedInput p.2) (by
    exact project_ok false (tally e) (point p))]
  cases side <;> exact NumericInput.whole_coordinate _ _

def machine := cat (EmptyMachine.fixed [true]) (cat (scale true) (scale false))

theorem exact (e : ℕ) (p : Point) : (execute machine (pairWord (tally e) (point p)) []).val =
    pairInput (rescale ((1/2:ℚ)^e) p) := by
  rw [machine,cat_ok,cat_ok,EmptyMachine.fixed_ok,scale_ok,scale_ok]
  simp [pairInput,rescale,div_eq_mul_inv]

private def toList : Pass 1 where
  move q b := if q=0 then (if b then 1 else 0,none) else (0,some b)
  finish _ := some false

private theorem read (x tail : Word) : scan toList 0 (TMRegisterScan.record x++tail)=
    x++scan toList 0 tail := by
  induction x with
  | nil => rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

def finish := GraphScan.machine toList

theorem finish_ok (ps : List Point) : (execute finish (pack pairInput ps) []).val=coordList ps := by
  rw [finish,execute_scan]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change scan toList 0 (TMRegisterScan.record (pairInput p)++pack pairInput ps)=pairInput p++_
    rw [read,ih]

end MostLikelyDelaunay.PrecisionSite
