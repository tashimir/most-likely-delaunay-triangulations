-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CompositionLayout

namespace MostLikelyDelaunay.Compose
open WordMachine Registers RegisterLink CompositionLayout FaceCost

def states (p q : Machine) := TMLink.states (TMLink.states (SimulatorPipeline.allStates p) 1)
  (SimulatorPipeline.allStates q)

def stage1 (p : Machine) :=link (callLeft p) pass (fun _=>0)

def code (p q : Machine) : Code (states p q) 27 :=
  link (stage1 p) (callRight q) (fun _=>0)

def runtime (p q : Machine) : P :=
  let bits:=powP (.plus .var (.k 2)) p.exponent
  .plus (.plus (.plus (SimulatorPipeline.runtime p) bits) (.comp (SimulatorPipeline.runtime q) (.plus bits .var))) (.k 2)

theorem emitted_bound (p : Machine) (x r : Word) :
    (execute p x r).val.length≤(x.length+r.length+2)^p.exponent := by
  obtain ⟨h,_⟩:=simulate_bound p (clock (base x r) p.exponent).val (start p x r)
  simpa only [execute,List.length_reverse,start,List.length_nil,Nat.zero_add,clock_length,base,List.length_replicate] using h

theorem run (p q : Machine) (x r : Word) :
    ∃ n z,n≤(runtime p q).atN (x.length+r.length) ∧
      Steps (code p q) n (Driver.first (states p q) 25 x r) z ∧ action (code p q) z=none ∧
      z.outRev.reverse=(execute q (execute p x []).val r).val := by
  obtain ⟨a,f,ha,ap,as_,ao⟩:=SimulatorPipeline.pipeline_ok p x []
  obtain ⟨u,hu,cp⟩:=RegisterCall.path ap [] []
  change f.outRev=u++[] at hu
  simp only [List.append_nil] at hu cp
  rw [hu] at ao
  have fp:=RegisterLayout.path leftBank _ (seed r) cp
  have fs:=RegisterLayout.halt leftBank _ _ (seed r)
    ((RegisterCall.halt_iff _ f u []).2 as_)
  change Steps (callLeft p) a (leftFrame (SimulatorPipeline.first p x []) [] r) (leftFrame f u r) at fp
  change action (callLeft p) (leftFrame f u r)=none at fs
  let ws:=(leftFrame f u r).words
  have rev:=RegisterCall.reverse_output (k:=0) Fin.elim0 u [] []
  simp only [List.append_nil] at rev
  have mp:=RegisterLayout.path buffer _ ws rev
  have ms:=RegisterLayout.halt buffer _ _ ws (RegisterCall.reverse_halts (k:=0) Fin.elim0 u.reverse [])
  change Steps pass u.length (midFrame ws u []) (midFrame ws [] u.reverse) at mp
  change action pass (midFrame ws [] u.reverse)=none at ms
  rw [←middle_entry] at mp
  have sp:=sequence (callLeft p) pass (fun _=>0) fp fs mp
  have ss:=finish (callLeft p) pass (fun _=>0) _ ms
  obtain ⟨b,g,hb,bp,bs,bo⟩:=SimulatorPipeline.pipeline_ok q u.reverse r
  have gp:=RegisterLayout.path rightBank _ (midFrame ws [] u.reverse).words bp
  have gs:=RegisterLayout.halt rightBank _ _ (midFrame ws [] u.reverse).words bs
  have eq:=right_entry q f u r
  change renameFrame (fun _=>0) (midFrame ws [] u.reverse)=
    RegisterLayout.region rightBank (SimulatorPipeline.first q u.reverse r) (midFrame ws [] u.reverse).words at eq
  rw [←eq] at gp
  change Steps (callRight q) b
    (renameFrame (fun _=>0) (renameFrame (TMLink.right (SimulatorPipeline.allStates p) 1) (midFrame ws [] u.reverse))) _ at gp
  have total:=sequence (stage1 p) (callRight q) (fun _=>0) sp ss gp
  have halted:=finish (stage1 p) (callRight q) (fun _=>0) _ gs
  rw [left_entry] at total
  rw [ao] at bo
  have start : RegisterLink.renameFrame (TMLink.left (TMLink.states (SimulatorPipeline.allStates p) 1) (SimulatorPipeline.allStates q))
    (RegisterLink.renameFrame (TMLink.left (SimulatorPipeline.allStates p) 1) (Driver.first (SimulatorPipeline.allStates p) 25 x r))=
    Driver.first (states p q) 25 x r := by rfl
  rw [start] at total
  refine ⟨_,_,?_,total,halted,bo⟩
  let m:=x.length+r.length
  let B:=(m+2)^p.exponent
  have length_le : u.length≤B := by
    have e:=congrArg List.length ao
    rw [List.length_reverse] at e
    rw [e]
    exact (emitted_bound p x []).trans (Nat.pow_le_pow_left (by simp [m]) _)
  have first_le : a≤(SimulatorPipeline.runtime p).atN m := by
    have e : a≤(SimulatorPipeline.runtime p).atN (x.length+([]:Word).length) := by
      simpa only [SimulatorPipeline.runtime,P.atN,powP_at,CoinsFuel.spentP_eval] using ha
    exact e.trans ((SimulatorPipeline.runtime p).monotone (by simp [m]))
  have last_le : b≤(SimulatorPipeline.runtime q).atN (B+m) := by
    have e : b≤(SimulatorPipeline.runtime q).atN (u.reverse.length+r.length) := by
      simpa only [SimulatorPipeline.runtime,P.atN,powP_at,CoinsFuel.spentP_eval] using hb
    apply e.trans ((SimulatorPipeline.runtime q).monotone ?_)
    simp only [List.length_reverse];dsimp only [m];omega
  simp only [runtime,P.atN,powP_at]
  change a+u.length+1+b+1≤(SimulatorPipeline.runtime p).atN m+B+(SimulatorPipeline.runtime q).atN (B+m)+2
  omega

def machine (p q : Machine) :=Driver.machine (k:=25) (code p q) (runtime p q)

theorem exact_result (p q : Machine) (x r : Word) :
    (execute (machine p q) x r).val=(execute q (execute p x []).val r).val :=
  Driver.execute_program (code p q) (runtime p q) _ (run p q) x r

end MostLikelyDelaunay.Compose
