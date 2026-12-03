-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.PrecisionSite

namespace MostLikelyDelaunay.PrecisionSites
open WordMachine QueryWriter CompilePair CompileLists PrecisionWords
open CompileRowBits (point)
open CompileUnary (tally)
open PrecisionMachine (input exponent)
open SingleSchedule ScheduleParams GridCurves GenericCentres
open scoped ParamArithmetic

def machine := Compose.machine (MapEnv.machine PrecisionSite.machine) PrecisionSite.finish

theorem exact (e : ℕ) (ps : List Point) :
    (execute machine (pairWord (tally e) (pack point ps)) []).val =
    coordList (ps.map (rescale ((1/2:ℚ)^e))) := by
  rw [machine,Compose.exact_result,MapEnv.exact_map tally point pairInput
    (fun j p=>rescale ((1/2:ℚ)^j) p) _ PrecisionSite.exact,PrecisionSite.finish_ok]

private def mapped (F : Constants) := mk
  (Compose.machine (GraphScan.machine (project true)) (exponent F).machine)
  (GraphScan.machine (project false))

def scheduled (F : Constants) := Compose.machine (mapped F) machine

theorem scheduled_exact (F : Constants) (i : Input) (ps : List Point) :
    (execute (scheduled F) (pairWord (input i) (pack point ps)) []).val=
    coordList (ps.map (rescale ((sig F).val i))) := by
  rw [scheduled,Compose.exact_result,mapped,mk_ok,Compose.exact_result,
    project_ok,project_ok]
  change (execute machine (pairWord (execute (exponent F).machine (input i) []).val (pack point ps)) []).val=_
  rw [PrecisionMachine.exact_precision,exact,NumericFinish.sig_eq]

theorem placement (F : Constants) (i : Input) (shifted : List Point) :
    let σ:=(sig F).val i
    let τ:=(tau F).val i
    let placed:=GenericPlacement.place ∅ (σ*τ/32) shifted
    (execute (scheduled F) (pairWord (input i) (pack point placed)) []).val=
      coordList (StabilityJitterBits.code.val (shifted,σ,τ)) := by
  dsimp only
  rw [scheduled_exact,StabilityJitterBits.value]
  rfl

theorem bit_cost (F : Constants) : ∃ C d : ℕ, ∀ i : Input,∀ ps : List Point,
    let x:=pairWord (input i) (pack point ps)
    (execute (scheduled F) x []).val.length+(execute (scheduled F) x []).cost ≤ C*(x.length+1)^d := by
  obtain ⟨C,d,h⟩:=cost (scheduled F)
  exact ⟨C,d,fun i ps=>by simpa using h (pairWord (input i) (pack point ps)) []⟩

end MostLikelyDelaunay.PrecisionSites
