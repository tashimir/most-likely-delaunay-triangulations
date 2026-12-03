-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.KeepLayout

namespace MostLikelyDelaunay.KeepLeft
open WordMachine Registers RegisterLink KeepLayout FaceCost

def stage1 (p : Machine) :=link (callLeft p) pass (fun _=>0)

def work (p q : Machine) :=link (stage1 p) (callRight q) (fun _=>0)

def code (p q : Machine) :=link copy (work p q) (fun _=>0)

def runtime (p q : Machine) : P :=
  let bits:=powP (.plus .var (.k 2)) p.exponent
  .plus (.plus (.plus (.plus (.times (.k 2) .var) (SimulatorPipeline.runtime p)) bits)
    (.comp (SimulatorPipeline.runtime q) (.plus .var bits))) (.k 4)

theorem run (p q : Machine) (x r : Word) :
    ∃ n z,n≤(runtime p q).atN (x.length+r.length) ∧
      Steps (code p q) n (Driver.first _ 25 x r) z ∧ action (code p q) z=none ∧
      z.outRev.reverse=(execute q x (execute p x r).val).val := by
  have keep:=RegisterLayout.path inputCopy _ (one 1 r) (TapeCopy.copies x [])
  have kh:=RegisterLayout.halt inputCopy _ _ (one 1 r) (TapeCopy.halts x [])
  change Steps copy (2*x.length+1) (before x r) (copied x r) at keep
  change action copy (copied x r)=none at kh
  obtain ⟨a,f,ha,ap,as_,ao⟩:=SimulatorPipeline.pipeline_ok p x r
  obtain ⟨u,hu,cp⟩:=RegisterCall.path ap [] []
  change f.outRev=u++[] at hu
  simp only [List.append_nil] at hu cp
  rw [hu] at ao
  have fp:=RegisterLayout.path leftBank _ (one 14 x) cp
  have fs:=RegisterLayout.halt leftBank _ _ (one 14 x)
    ((RegisterCall.halt_iff _ f u []).2 as_)
  change Steps (callLeft p) a (leftFrame (SimulatorPipeline.first p x r) [] x) (leftFrame f u x) at fp
  change action (callLeft p) (leftFrame f u x)=none at fs
  let ws:=(leftFrame f u x).words
  have rev:=RegisterCall.reverse_output (k:=0) Fin.elim0 u [] []
  simp only [List.append_nil] at rev
  have mp:=RegisterLayout.path buffer _ ws rev
  have ms:=RegisterLayout.halt buffer _ _ ws (RegisterCall.reverse_halts (k:=0) Fin.elim0 u.reverse [])
  change Steps pass u.length (midFrame ws u []) (midFrame ws [] u.reverse) at mp
  change action pass (midFrame ws [] u.reverse)=none at ms
  rw [←middle_entry] at mp
  have sp:=sequence (callLeft p) pass (fun _=>0) fp fs mp
  have ss:=finish (callLeft p) pass (fun _=>0) _ ms
  obtain ⟨b,g,hb,bp,bs,bo⟩:=SimulatorPipeline.pipeline_ok q x u.reverse
  have gp:=RegisterLayout.path rightBank _ (midFrame ws [] u.reverse).words bp
  have gs:=RegisterLayout.halt rightBank _ _ (midFrame ws [] u.reverse).words bs
  have eq:=right_entry q f u x
  change renameFrame (fun _=>0) (midFrame ws [] u.reverse)=
    RegisterLayout.region rightBank (SimulatorPipeline.first q x u.reverse) (midFrame ws [] u.reverse).words at eq
  rw [←eq] at gp
  change Steps (callRight q) b
    (renameFrame (fun _=>0) (renameFrame (TMLink.right (SimulatorPipeline.allStates p) 1) (midFrame ws [] u.reverse))) _ at gp
  have rest:=sequence (stage1 p) (callRight q) (fun _=>0) sp ss gp
  have rh:=finish (stage1 p) (callRight q) (fun _=>0) _ gs
  rw [←left_entry] at rest
  change Steps (work p q) _ (renameFrame (fun _=>0) (copied x r)) _ at rest
  have total:=sequence copy (work p q) (fun _=>0) keep kh rest
  have halt:=finish copy (work p q) (fun _=>0) _ rh
  rw [copy_entry] at total
  rw [ao] at bo
  refine ⟨_,_,?_,total,halt,bo⟩
  let m:=x.length+r.length
  let B:=(m+2)^p.exponent
  have length_le : u.length≤B := by
    have e:=congrArg List.length ao
    rw [List.length_reverse] at e
    rw [e]
    exact Compose.emitted_bound p x r
  have first_le : a≤(SimulatorPipeline.runtime p).atN m := by
    simpa only [SimulatorPipeline.runtime,P.atN,powP_at,CoinsFuel.spentP_eval,m] using ha
  have last_le : b≤(SimulatorPipeline.runtime q).atN (m+B) := by
    have e : b≤(SimulatorPipeline.runtime q).atN (x.length+u.reverse.length) := by
      simpa only [SimulatorPipeline.runtime,P.atN,powP_at,CoinsFuel.spentP_eval] using hb
    apply e.trans ((SimulatorPipeline.runtime q).monotone ?_)
    simp only [List.length_reverse];dsimp only [m];omega
  simp only [runtime,P.atN,powP_at]
  change 2*x.length+1+(a+u.length+1+b+1)+1≤2*m+(SimulatorPipeline.runtime p).atN m+B+
    (SimulatorPipeline.runtime q).atN (m+B)+4
  have enough : x.length≤m := by simp [m]
  omega

def machine (p q : Machine) := Driver.machine (k:=25) (code p q) (runtime p q)

theorem exact_result (p q : Machine) (x r : Word) :
    (execute (machine p q) x r).val=(execute q x (execute p x r).val).val :=
  Driver.execute_program (code p q) (runtime p q) _ (run p q) x r

end MostLikelyDelaunay.KeepLeft
