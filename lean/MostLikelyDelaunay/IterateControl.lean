-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.KeepLeft

namespace MostLikelyDelaunay.IterateControl
open WordMachine Registers TMTable StackTape RegisterLink
open TMLink (states left right)

def layout : RegisterLayout.Layout 14 15 where
  index:=![0,14,2,3,4,5,6,7,8,9,10,11,12,13]
  slot:=![some 0,none,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 1]
  find:=by decide

def logical (v : Fin 13→α) (buf counter : α) : Fin 15→α :=
  ![v 0,counter,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,buf,v 1]

def proc (p : Machine) := RegisterLayout.place layout (RegisterCall.capture (SimulatorPipeline.code p))
abbrev size (p : Machine) := states 3 (SimulatorPipeline.allStates p)
abbrev gate (p : Machine) (q : Fin 4) := left 3 (SimulatorPipeline.allStates p) q
abbrev callee (p : Machine) := right 3 (SimulatorPipeline.allStates p)
def reg (p : Machine) (q : State (size p)) (v : Fin 13→Word) (b c o : Word) : Frame (size p) 15 :=
  ⟨q,logical v b c,o⟩
def clean (x : Word) : Fin 13→Word := Fin.cons x (fun _=>[])
def peek (h : Fin 15→α) : Fin 13→α := ![h 0,h 14,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,h 12]
def internal (h : Fin 15→Cell) := decide (∃ j,(peek h j).isSome=true)

def code (p : Machine) : Code (size p) 15 := fun q h=>
  if hs:q.val<4 then
    match q.val with
    | 0=>if (h 1).isSome then some ⟨callee p 0,logical (fun _=>.keep) .keep .pop,none⟩
      else some ⟨gate p 1,fun _=>.keep,none⟩
    | 1=>(h 0).map (fun a=>⟨gate p 1,logical (Fin.cons .pop (fun _=>.keep)) .keep .keep,some a⟩)
    | 2=>if internal h then some ⟨gate p 2,logical (fun _=>.pop) .keep .keep,none⟩
      else some ⟨gate p 3,fun _=>.keep,none⟩
    | _=>match h 13 with
      | none=>some ⟨gate p 0,fun _=>.keep,none⟩
      | some a=>some ⟨gate p 3,logical (Fin.cons (.push a) (fun _=>.keep)) .pop .keep,none⟩
  else
    let s : State (SimulatorPipeline.allStates p):=⟨q.val-4,by have:=q.isLt;unfold size TMLink.states at this;omega⟩
    match proc p s h with
    | some i=>some (renameInst (callee p) i)
    | none=>some ⟨gate p 2,fun _=>.keep,none⟩

theorem at_call (p : Machine) (f : Frame (SimulatorPipeline.allStates p) 15) :
    action (code p) (renameFrame (callee p) f)=match action (proc p) f with
    | some i=>some (renameInst (callee p) i)
    | none=>some ⟨gate p 2,fun _=>.keep,none⟩ := by
  change code p (callee p f.state) _=_
  simp [code,callee,right,action,renameFrame]

theorem transfer (p : Machine) {n f z} (run : Steps (proc p) n f z) :
    Steps (code p) n (renameFrame (callee p) f) (renameFrame (callee p) z) := by
  induction run with
  | done=>exact .done _
  | more h _ ih=>
    apply Steps.more (i:=renameInst (callee p) _)
    · rw [at_call,h]
    · exact ih

theorem grow {s k} {g : Code s k} {n} {f z : Frame s k} (run : Steps g n f z) (j : Fin k) :
    (z.words j).length≤(f.words j).length+n := by
  induction run with
  | done=>omega
  | @more n f i z h _ ih=>
    have a:(advance f i).words j=(i.ops j).apply (f.words j):=rfl
    rw [a] at ih
    cases hi:i.ops j with
    | keep=>simp only [hi,Op.apply] at ih;omega
    | push b=>simp only [hi,Op.apply,List.length_cons] at ih;omega
    | pop=>simp only [hi,Op.apply] at ih; have le: (f.words j).tail.length≤(f.words j).length:=by cases f.words j <;> simp
           omega

private theorem layout_eq {s} (f : Frame s 13) (b c : Word) :
    (RegisterLayout.region layout (RegisterCall.store f b []) (fun _=>c)).words=logical f.words b c := by
  funext i;fin_cases i <;> rfl

theorem step_call (p : Machine) (x r : Word) :
    ∃ t v b,t≤(SimulatorPipeline.runtime p).atN x.length+1 ∧
    (∀ j,(v j).length≤x.length+t) ∧ b.reverse=(execute p x []).val ∧ b.length≤t ∧
    Steps (code p) t (reg p (callee p 0) (clean x) [] r [])
      (reg p (gate p 2) v b r []) := by
  obtain ⟨n,z,hn,run,stop,out⟩:=SimulatorPipeline.pipeline_ok p x []
  obtain ⟨b,hb,captured⟩:=RegisterCall.path run [] []
  change z.outRev=b++[] at hb
  simp only [List.append_nil] at hb captured
  rw [hb] at out
  let f:=RegisterLayout.region layout (RegisterCall.store z b []) (fun _=>r)
  have rr:=RegisterLayout.path layout _ (fun _=>r) captured
  have stop':action (proc p) f=none:=RegisterLayout.halt layout _ _ _ ((RegisterCall.halt_iff _ _ _ _).2 stop)
  have go:=transfer p rr
  have last : Steps (code p) 1 (renameFrame (callee p) f) (reg p (gate p 2) z.words b r []) := by
    apply Steps.more (i:=⟨gate p 2,fun _=>.keep,none⟩)
    · rw [at_call,stop']
    · unfold reg;rw [←layout_eq z b r];exact .done _
  have eqn : (RegisterLayout.region layout (RegisterCall.store (SimulatorPipeline.first p x []) [] []) (fun _=>r)).words=logical (clean x) [] r := by
    rw [layout_eq];rfl
  have start : renameFrame (callee p) (RegisterLayout.region layout (RegisterCall.store (SimulatorPipeline.first p x []) [] []) (fun _=>r))=reg p (callee p 0) (clean x) [] r [] := by
    change (⟨_,_,_⟩ : Frame _ _)=_;rw [eqn];rfl
  rw [start] at go
  have size0 (j : Fin 13) : ((SimulatorPipeline.first p x []).words j).length≤x.length := by
    fin_cases j <;> first | exact le_rfl | exact Nat.zero_le _
  have outle : b.length≤n := by
    have h:=grow captured (Fin.last 13)
    simpa only [RegisterCall.store,Fin.lastCases_last,List.length_nil,Nat.zero_add] using h
  exact ⟨n+1,z.words,b,by simpa only [SimulatorPipeline.runtime,FaceCost.P.atN,FaceCost.powP_at,List.length_nil,Nat.add_zero,CoinsFuel.spentP_eval,Nat.add_le_add_iff_right] using hn,
    fun j=>(grow run j).trans (by have:=size0 j;omega),out,by omega,append _ go last⟩

end MostLikelyDelaunay.IterateControl
