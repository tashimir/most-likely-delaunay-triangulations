-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.DeterministicIteration
import MostLikelyDelaunay.KeepLeft

namespace MostLikelyDelaunay.DeterministicEntry
open WordMachine Registers RegisterLayout RegisterLink SimulatorPipeline
open TMTable TMCall TMProgram TMCompile TMStep Driver
open StackTape FaceCost

private def inputCopy : Layout 3 29 where
  index:=![0,14,26]
  slot:=![some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,some 1,none,none,none,none,none,none,none,none,none,none,none,some 2,none,none]
  find:=by decide

private def leftBank : Layout 14 29 where
  index:=![0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  slot:=![some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  find:=by decide

private def rightBank : Layout 15 29 where
  index:=![14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]
  slot:=![none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14]
  find:=by decide

private def buffer : Layout 2 29 where
  index:=![13,15]
  slot:=![none,none,none,none,none,none,none,none,none,none,none,none,none,some 0,none,some 1,none,none,none,none,none,none,none,none,none,none,none,none,none]
  find:=by decide

private def one (j : Fin 29) (w : Word) (h : Fin 29) :=if h=j then w else []

private def before (x r : Word) :=region inputCopy (TapeCopy.view 0 x [] [] []) (one 1 r)
private def copied (x r : Word) :=region inputCopy (TapeCopy.view 1 x x [] []) (one 1 r)
private def leftFrame {s} (f : Frame s 13) (u x : Word) := region leftBank (RegisterCall.store f u []) (one 14 x)

private def midFrame (words : Fin 29→Word) (u v : Word) :=
  region buffer (RegisterCall.buffers (k:=0) Fin.elim0 u v []) words

private def copy :=place inputCopy TapeCopy.code
private def callLeft (p : Machine) :=place leftBank (RegisterCall.capture (SimulatorPipeline.code p))
private def pass :=place buffer (RegisterCall.reverseOnto 0)
private def callRight (q : Machine) :=place rightBank (IterateControl.code q)

private theorem copy_entry (x r : Word) : before x r=Driver.first 1 27 x r := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame 1 29));funext j;fin_cases j <;> rfl

private theorem left_entry (p : Machine) (x r : Word) :
    renameFrame (fun _=>0) (copied x r)=leftFrame (SimulatorPipeline.first p x r) [] x := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (allStates p) 29));funext j;fin_cases j <;> rfl

private theorem middle_entry {s} (f : Frame s 13) (u x : Word) :
    renameFrame (fun _=>0) (leftFrame f u x)=midFrame (leftFrame f u x).words u [] := by
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame 1 29));funext j;fin_cases j <;> rfl

private theorem right_entry {s} (q : Machine) (f : Frame s 13) (u x : Word) :
    let v:=midFrame (leftFrame f u x).words [] u.reverse
    renameFrame (fun _=>0) v=region rightBank (Driver.first (IterateControl.size q) 13 x u.reverse) v.words := by
  dsimp only
  apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (IterateControl.size q) 29));funext j;fin_cases j <;> rfl

private def stage1 (p : Machine) :=link (callLeft p) pass (fun _=>0)
private def thenLoop (p q : Machine) :=link (stage1 p) (callRight q) (fun _=>0)
private def driver (p q : Machine) :=link copy (thenLoop p q) (fun _=>0)
def routine (p q : Machine) := seq (Bootstrap.boot 27) (program (driver p q))

open private path_of_trace per from MostLikelyDelaunay.Iterate

theorem computes (p q : Machine) :
    ∃ C d : ℕ,∀ (x : Word) (f : ℕ→Word) (W : ℕ),
    let r:=(execute p x []).val
    f 0=x → (∀ j<r.length,(execute q (f j) []).val=f (j+1)) →
    (∀ j≤r.length,(f j).length≤W) →
    let R:=routine p q
    ∃ steps last,steps≤C*(x.length+r.length+W+2)^d ∧
      Runs R.control steps (start (compile R.control 0) x []) last ∧
      R.control (key last)=none ∧ last.outRev.reverse=f r.length := by
  let tim : P:=.plus (.plus (.times (.k 4) .var) (.k 8))
    (.plus (runtime p) (Iterate.runtime q .var))
  let states:=TMLink.states 1 (TMLink.states
    (TMLink.states (allStates p) 1) (IterateControl.size q))
  let pol:=budget states 29 (loading 27) tim
  obtain ⟨C,d,cap⟩:=pol.power
  refine ⟨C,d,?_⟩
  intro x f W
  dsimp only
  intro init next small
  let r:=(execute p x []).val
  let B:=x.length+r.length+W+1
  have xle : x.length≤B := by dsimp [B];omega
  have rle : r.length≤B := by dsimp [B];omega
  have wle : W≤B := by dsimp [B];omega
  have keep:=RegisterLayout.path inputCopy _ (one 1 []) (TapeCopy.copies x [])
  have kh:=RegisterLayout.halt inputCopy _ _ (one 1 []) (TapeCopy.halts x [])
  change Steps copy (2*x.length+1) (before x []) (copied x []) at keep
  change action copy (copied x [])=none at kh
  obtain ⟨a,fz,ha,ap,as_,ao⟩:=SimulatorPipeline.pipeline_ok p x []
  obtain ⟨u,hu,cp⟩:=RegisterCall.path ap [] []
  change fz.outRev=u++[] at hu
  simp only [List.append_nil] at hu cp
  rw [hu] at ao
  have fp:=RegisterLayout.path leftBank _ (one 14 x) cp
  have fs:=RegisterLayout.halt leftBank _ _ (one 14 x)
    ((RegisterCall.halt_iff _ fz u []).2 as_)
  change Steps (callLeft p) a (leftFrame (SimulatorPipeline.first p x []) [] x) (leftFrame fz u x) at fp
  change action (callLeft p) (leftFrame fz u x)=none at fs
  let ws:=(leftFrame fz u x).words
  have rev:=RegisterCall.reverse_output (k:=0) Fin.elim0 u [] []
  simp only [List.append_nil] at rev
  have mp:=RegisterLayout.path buffer _ ws rev
  have ms:=RegisterLayout.halt buffer _ _ ws (RegisterCall.reverse_halts (k:=0) Fin.elim0 u.reverse [])
  change Steps pass u.length (midFrame ws u []) (midFrame ws [] u.reverse) at mp
  change action pass (midFrame ws [] u.reverse)=none at ms
  rw [←middle_entry] at mp
  have sp:=sequence (callLeft p) pass (fun _=>0) fp fs mp
  have ss:=finish (callLeft p) pass (fun _=>0) _ ms
  obtain ⟨b,g,hb,bp,bs,bo⟩:=path_of_trace q W f r 0 (by simpa using next) (by simpa using small)
  rw [init] at bp
  have startReg : IterateControl.reg q (IterateControl.gate q 0) (IterateControl.clean x) [] r []=
      Driver.first (IterateControl.size q) 13 x r := by
    apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (IterateControl.size q) 15));funext i;fin_cases i <;> rfl
  rw [startReg,show r=u.reverse from ao.symm] at bp
  have gp:=RegisterLayout.path rightBank _ (midFrame ws [] u.reverse).words bp
  have gs:=RegisterLayout.halt rightBank _ _ (midFrame ws [] u.reverse).words bs
  rw [←right_entry q fz u x] at gp
  change Steps (callRight q) b
    (renameFrame (fun _=>0) (renameFrame (TMLink.right (allStates p) 1) (midFrame ws [] u.reverse))) _ at gp
  have rest:=sequence (stage1 p) (callRight q) (fun _=>0) sp ss gp
  have rh:=finish (stage1 p) (callRight q) (fun _=>0) _ gs
  rw [←left_entry] at rest
  change Steps (thenLoop p q) _ (renameFrame (fun _=>0) (copied x [])) _ at rest
  have path:=sequence copy (thenLoop p q) (fun _=>0) keep kh rest
  have halt:=finish copy (thenLoop p q) (fun _=>0) _ rh
  rw [copy_entry] at path
  have firstBound : a≤(runtime p).atN B := by
    apply le_trans _ ((runtime p).monotone xle)
    simpa only [runtime,P.atN,powP_at,CoinsFuel.spentP_eval,List.length_nil,Nat.add_zero] using ha
  have perLe : per q W≤per q B := by unfold per; gcongr; exact (runtime q).monotone wle
  have loopBound : b≤(Iterate.runtime q .var).atN B := by
    change b≤B*per q B+(B+1)
    exact hb.trans (Nat.add_le_add (Nat.mul_le_mul rle perLe) (by omega))
  have ul:u.length=r.length := by simpa only [List.length_reverse] using congrArg List.length ao
  obtain ⟨t,ht,boot⟩:=start_ok states 27 x []
  obtain ⟨k,hk,program⟩:=program_ok (driver p q) path halt
  have runBound : 2*x.length+1+(a+u.length+1+b+1)+1≤tim.atN B := by
    simp only [tim,P.atN];omega
  have prepB : t+regBits (first states 27 x [])≤(loading 27).atN B :=
    ht.trans ((loading 27).monotone (by simpa using xle))
  have room : regBits (first states 27 x [])+(2*x.length+1+(a+u.length+1+b+1)+1)+1≤
    (loading 27).atN B+tim.atN B+1 := by omega
  have timeK:=(hk.trans (quadratic _ _ _ _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  change k≤(TMStep.work states 29 (1+2*29)+2)*((loading 27).atN B+tim.atN B+1)^2 at timeK
  have fits:t+(k+1)≤pol.atN B := by simp only [pol,budget,P.atN,powP_at];omega
  let st:=start (compile (routine p q).control 0) x []
  have loaded:tapeMatch st ⟨x,[],[],[]⟩:=⟨load_rep _,load_rep _,load_rep _,rfl⟩
  obtain ⟨last,h,stop,shape⟩:=(boot.seq program) st rfl loaded
  exact ⟨_,last,fits.trans (cap B),h,stop,(congrArg List.reverse shape.2.2.2).trans
    (by change g.outRev.reverse=_; simpa using bo)⟩

end MostLikelyDelaunay.DeterministicEntry
