-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SimulatorPipeline
import MostLikelyDelaunay.Driver

namespace MostLikelyDelaunay.SimulatorPipeline
open WordMachine FaceCost

theorem first_eq (p : Machine) (x r : Word) :
    first p x r=Driver.first (allStates p) 11 x r := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Registers.Frame (allStates p) 13))
  funext j
  fin_cases j <;> rfl

def recompile (p : Machine) : Machine :=
  Driver.machine (k:=11) (code p) (runtime p)

theorem recompile_exact (p : Machine) (x r : Word) :
    (execute (recompile p) x r).val=(execute p x r).val := by
  apply Driver.execute_program (k:=11) (code p) (runtime p) (fun x r=>(execute p x r).val)
  intro x r
  rw [←first_eq]
  simpa only [runtime,P.atN,powP_at,CoinsFuel.spentP_eval] using pipeline_ok p x r

end MostLikelyDelaunay.SimulatorPipeline
