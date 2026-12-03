-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RegisterLink
import MostLikelyDelaunay.CoinsFuelNative
import MostLikelyDelaunay.GraphBoot

namespace MostLikelyDelaunay.SimulatorPipeline
open WordMachine Registers RegisterLink FaceCost

abbrev loaderStates (p : Machine) := TMLink.states GraphBoot.States (Stacks.size p.states)
abbrev allStates (p : Machine) := TMLink.states (p.exponent+12) (loaderStates p)

def loadAndRun (p : Machine) : Code (loaderStates p) 13 :=
  link GraphBoot.code (Subclock.interpreter p) (GraphBoot.resume p)

def code (p : Machine) : Code (allStates p) 13 :=
  link (CoinsFuel.code p.exponent) (loadAndRun p) (fun _=>0)

def first (p : Machine) (x r : Word) : Frame (allStates p) 13 :=
  renameFrame (TMLink.left _ _) (CoinsFuel.startFrame p.exponent x r [])

private theorem after_clock (p : Machine) (x r : Word) :
    let ticks:=(clock (base x r) p.exponent).val
    renameFrame (fun _=>0) (CoinsFuel.endFrame p.exponent x r [])=
      renameFrame (TMLink.left _ (Stacks.size p.states))
        (GraphBoot.input x r (List.replicate ticks.length true)) := by
  simp only [clock_length,base,List.length_replicate]
  rfl

theorem pipeline_ok (p : Machine) (x r : Word) :
    let m:=x.length+r.length
    ∃ n z,n≤CoinsFuel.spent p.exponent m+2*m+7+(m+2)^p.exponent ∧
      Steps (code p) n (first p x r) z ∧ action (code p) z=none ∧ z.outRev.reverse=(execute p x r).val := by
  let u:=(clock (base x r) p.exponent).val
  let ticks:=List.replicate u.length true
  obtain ⟨t,z,ht,sim,halt,out⟩:=Subclock.execute_exact p x r
  have init:=GraphBoot.initialized x r ticks
  have same : renameFrame (GraphBoot.resume p) (GraphBoot.terminal x r ticks)=
      Subclock.registers p u (start p x r) := GraphBoot.same_registers p x r u
  rw [←same] at sim
  have a:=sequence GraphBoot.code _ (GraphBoot.resume p) init
    (GraphBoot.terminal_halt x r ticks) sim
  have ah:=finish GraphBoot.code _ (GraphBoot.resume p) _ halt
  change Steps (loadAndRun p) _ _ _ at a
  change action (loadAndRun p) _=none at ah
  have bridge:=after_clock p x r
  change renameFrame (fun _=>0) (CoinsFuel.endFrame p.exponent x r [])=
    renameFrame (TMLink.left _ _) (GraphBoot.input x r ticks) at bridge
  rw [←bridge] at a
  obtain ⟨gen,gh⟩:=CoinsFuel.generate p.exponent x r []
  have full:=sequence _ (loadAndRun p) (fun _=>0) gen gh a
  have done_:=finish (CoinsFuel.code p.exponent) (loadAndRun p) (fun _=>0) _ ah
  refine ⟨_,_,?_,full,done_,out⟩
  have hx : x.tail.length≤x.length := by cases x <;> simp
  have hr : r.tail.length≤r.length := by cases r <;> simp
  omega

def runtime (p : Machine) : P :=.plus
  (.plus (.plus (CoinsFuel.spentP p.exponent) (.times (.k 2) .var)) (.k 7))
  (powP (.plus .var (.k 2)) p.exponent)

end MostLikelyDelaunay.SimulatorPipeline
