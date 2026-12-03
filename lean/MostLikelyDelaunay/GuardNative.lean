-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.OracleAssembly
import MostLikelyDelaunay.CoinsReplyGuard
import MostLikelyDelaunay.NativePipeline

namespace MostLikelyDelaunay.GuardNative
open WordMachine TMTable TMCall TMStep SimulatorPipeline TMCompile FaceCost

private def exchData (w : Data) : Data := ⟨w.r,w.x,w.w,w.outRev⟩
private def exchConfig {s} (c : Config s) : Config s := ⟨c.state,c.r,c.x,c.w,c.outRev⟩
private def exchAct {s} (a : Action s) : Action s := ⟨a.next,a.r,a.x,a.w,a.emit⟩
private def exchCode {s} (g : Control s) : Control s := fun (q,x,r,w)=>(g (q,r,x,w)).map exchAct
private def exch (q : Routine) : Routine := ⟨q.s,exchCode q.control⟩

private theorem exch_step {s} (g : Control s) (c : Config s) :
    step (exchCode g) (exchConfig c)=(step g c).map exchConfig := by
  change (((g (key c)).map exchAct).map _)=(((g (key c)).map _).map _)
  cases h:g (key c) <;> rfl

private theorem exch_run {s} (g : Control s) {n} {c z : Config s} (h : Runs g n c z) :
    Runs (exchCode g) n (exchConfig c) (exchConfig z) := by
  induction h with
  | done=>exact .done _
  | more h _ ih=>exact .more (by rw [exch_step,h];rfl) ih

private theorem exch_match {s} {c : Config s} {x : Data} (m : tapeMatch c x) :
    tapeMatch (exchConfig c) (exchData x) := ⟨m.2.1,m.1,m.2.2⟩

private theorem exch_ok {p n x y} (h : Contract p n x y) :
    Contract (exch p) n (exchData x) (exchData y) := by
  intro c zero matched
  obtain ⟨z,run,halt,eq⟩:=h (exchConfig c) zero (exch_match matched)
  refine ⟨exchConfig z,exch_run _ run,?_,exch_match eq⟩
  change (p.control (key z)).map exchAct=none
  rw [halt];rfl

private def call (v : Machine) : Routine := seq (Bootstrap.boot 11) (TMProgram.program (code v))
private def callBound (v : Machine) := budget (allStates v) 13 (Driver.loading 11) (runtime v)

private theorem call_ok (v : Machine) (x r : Word) : ∃ (n : ℕ) (y : Data),
    n≤(callBound v).atN (x.length+r.length) ∧ Contract (call v) n ⟨x,r,[],[]⟩ y ∧
    y.outRev.reverse=(execute v x r).val := by
  let s:=allStates v
  let m:=x.length+r.length
  obtain ⟨t,ht,boot⟩:=Driver.start_ok s 11 x r
  rw [←first_eq v x r] at boot ht
  obtain ⟨i,z,hi,path,halt,ok⟩:=pipeline_ok v x r
  have T : i≤(runtime v).atN m := by
    simpa only [m,runtime,P.atN,powP_at,CoinsFuel.spentP_eval] using hi
  obtain ⟨u,hu,run⟩:=TMProgram.program_ok _ path halt
  have room : regBits (first v x r)+i+1≤(Driver.loading 11).atN m+(runtime v).atN m+1 := by
    change t+_≤(Driver.loading 11).atN m at ht
    omega
  have bound: u≤(TMStep.work s 13 (1+2*13)+2)*
      ((Driver.loading 11).atN m+(runtime v).atN m+1)^2 :=
    (hu.trans (TMProgram.quadratic s 13 i _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  refine ⟨t+(u+1),stopped z,?_,boot.seq run,ok⟩
  change t+_≤(Driver.loading 11).atN m at ht
  change t+(u+1)≤(Driver.loading 11).atN m+((TMStep.work s 13 (1+2*13)+2)*
    ((Driver.loading 11).atN m+(runtime v).atN m+1)^2+1)
  omega

private def body (v : Machine) := exch (CoinsReply.guarded (exch (call v)))

private def bound (v : Machine) : P := .plus (.times (.k 4) (.plus .var (.k 1))) (.plus (callBound v) (.k 6))
def machine (v : Machine) := compile (body v).control (degree (bound v))

private theorem extract (v : Machine) (x r : Word) {y : Data} {n} (time : n≤(bound v).atN (x.length+r.length))
    (ok : Contract (body v) n ⟨x,r,[],[]⟩ y) : (execute (machine v) x r).val=y.outRev.reverse := by
  obtain ⟨z,path,halt,rep⟩:=ok (start (machine v) x r) rfl
    ⟨StackTape.load_rep _,StackTape.load_rep _,StackTape.load_rep _,rfl⟩
  exact (run_clock _ _ _ _ path halt (time.trans (degree_bounds _ _))).trans (congrArg List.reverse rep.2.2.2)

theorem rejected (v : Machine) (x r : Word) (h : (FaceWire.decode r).val=none) :
    (execute (machine v) x r).val=[false] := by
  have a:=exch_ok (CoinsReply.reject (exch (call v)) r x [] h)
  exact extract v x r (y:=⟨x,r,[],[false]⟩) (by simp only [bound,P.atN];omega) a

theorem forwarded (v : Machine) (x r : Word) {fs} (h : (FaceWire.decode r).val=some fs) :
    (execute (machine v) x r).val=(execute v x r).val := by
  obtain ⟨n,y,time,run,answer⟩:=call_ok v x r
  have a:=exch_ok (CoinsReply.proceed (exch (call v)) r x [] h (exch_ok run))
  exact (extract v x r (y:=y) (by simp only [bound,P.atN];omega) a).trans answer

open ClassesEncoding OracleAssembly

def ValidReplyCode (F : SingleSchedule.Constants) (d : ℕ) (v : Machine) := ∀ w,Legal w →
    ∀ reply fs,(FaceWire.decode reply).val=some fs → (execute v w reply).val.headD false=
    (OneCallDecision.decideReply (decode w).val.1 (decode w).val.2
      (RepeatedConstruction.prepare F d (decode w).val.1).val.2 (some fs)).val

theorem all_replies {F d v} (h : ValidReplyCode F d v) : ReplyCode F d (machine v) := by
  intro w leg reply
  cases e:(FaceWire.decode reply).val with
  | none=>rw [rejected v w reply e];rfl
  | some fs=>rw [forwarded v w reply e];exact h w leg reply fs e

theorem compilation_of_geometry_and_valid_replies
    (geometry : ∀ F d,∃ p,GeometryCode F d p) (checker : ∀ F d,∃ v,ValidReplyCode F d v) :
    ClassesNative.Compilation MachineModel.basis := by
  apply compilation_of_geometry_and_reply geometry
  intro F d
  obtain ⟨v,h⟩:=checker F d
  exact ⟨machine v,all_replies h⟩

end MostLikelyDelaunay.GuardNative
