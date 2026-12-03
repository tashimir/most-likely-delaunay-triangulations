-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SeedPrefix
import MostLikelyDelaunay.CoinsPolyNative
import MostLikelyDelaunay.NativePipeline

namespace MostLikelyDelaunay.SeedProgram
open WordMachine Registers RegisterLink CoinsFuel CoinsPoly
open SeedPrefix TMTable FaceCost

def tailCode (p : Machine) :=
  link SeedPrefix.code (SimulatorPipeline.code p) (fun _=>0)

def code (p : Machine) (b : P) := link (evaluator b).program (tailCode p) (fun _=>0)

def budget (p : Machine) (b : P) : P :=
  let cap:=(evaluator b).cap
  .plus (.plus (.plus cap (.times (.k 2) (.plus (.plus .var cap) (.k 1)))) (SimulatorPipeline.runtime p)) (.k 2)

private theorem at_prefix {s} (q : State s) (x r : Word) (n : ℕ) :
    renameFrame (fun _=>(0:State 3)) (image q (clean x r n) [])=
      frame 0 x r [] (List.replicate n true) := by
  unfold renameFrame image frame
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem after_prefix (p : Machine) (x r : Word) :
    renameFrame (fun _=>(0:State (SimulatorPipeline.allStates p))) (frame 2 x r [] [])=
      SimulatorPipeline.first p x r := by
  rw [SimulatorPipeline.first_eq]
  unfold renameFrame Driver.first frame
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem begins (p : Machine) (b : P) (x r : Word) :
    renameFrame (TMLink.left (evaluator b).s (TMLink.states 3 (SimulatorPipeline.allStates p)))
      (image 0 (clean x r 0) [])=Driver.first _ 11 x r := by
  rw [←input_eq]
  rfl

def machine (p : Machine) (b : P) : Machine := Driver.machine (k:=11) (code p b) (budget p b)

theorem run_solver (p : Machine) (b : P) (x r : Word) :
    (execute (machine p b) x r).val=(execute p x (r.take (b.atN x.length))).val := by
  apply Driver.execute_program (k:=11) (code p b) (budget p b)
    (fun x r=>(execute p x (r.take (b.atN x.length))).val)
  intro x r
  let m:=x.length+r.length
  let n:=b.atN x.length
  let keep:=r.take n
  obtain ⟨t,q,ht,countPath,haltC⟩:=evaluate b x r []
  obtain ⟨a,ha,clip,haltA⟩:=take_seed x r (List.replicate n true)
  simp only [List.length_replicate] at clip haltA ha
  obtain ⟨z,last,hz,simulate,haltZ,out⟩:=SimulatorPipeline.pipeline_ok p x keep
  rw [←after_prefix] at simulate
  have tail:=sequence _ _ _ clip haltA simulate
  have end_:=finish SeedPrefix.code (SimulatorPipeline.code p) (fun _=>0) last haltZ
  change Steps (tailCode p) _ _ _ at tail
  change action (tailCode p) _=none at end_
  have mid : renameFrame (fun _=>(0:State (TMLink.states 3 (SimulatorPipeline.allStates p))))
      (image q (clean x r n) [])=
      renameFrame (TMLink.left 3 (SimulatorPipeline.allStates p))
        (frame 0 x r [] (List.replicate n true)) :=
    congrArg (renameFrame (TMLink.left 3 (SimulatorPipeline.allStates p))) (at_prefix q x r n)
  rw [←mid] at tail
  have path:=sequence _ (tailCode p) (fun _=>0) countPath haltC tail
  rw [begins] at path
  refine ⟨_,_,?_,path,finish (evaluator b).program (tailCode p) (fun _=>0) _ end_,out⟩
  have a₁ : (evaluator b).cap.atN x.length≤(evaluator b).cap.atN m :=
    (evaluator b).cap.monotone (Nat.le_add_right ..)
  have a₂ : z≤(SimulatorPipeline.runtime p).atN m := by
    apply le_trans _ ((SimulatorPipeline.runtime p).monotone (show x.length+keep.length≤m by
      dsimp [keep,m];simp))
    simpa only [SimulatorPipeline.runtime,P.atN,powP_at,CoinsFuel.spentP_eval] using hz
  change t+x.length+n≤_ at ht
  change t+(a+z+1)+1≤(evaluator b).cap.atN m+2*(m+(evaluator b).cap.atN m+1)+
    (SimulatorPipeline.runtime p).atN m+2
  dsimp only [m] at *
  omega

end MostLikelyDelaunay.SeedProgram
