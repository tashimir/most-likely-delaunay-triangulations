-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.TMCall

namespace MostLikelyDelaunay.TMBranch
open WordMachine StackTape TMTable TMLink TMCall

def union {s t} (a : Control s) (b : Control t) : Control (states s t) := fun (q,x,r,w)=>
  if h:q.val<s+1 then (a (⟨q.val,h⟩,x,r,w)).map (relabel (left s t))
  else
    let z:State t:=⟨q.val-(s+1),by have:=q.isLt;unfold states at this;omega⟩
    (b (z,x,r,w)).map (relabel (right s t))

theorem left_union {s t} (a : Control s) (b : Control t) (c : Config s) :
    union a b (key (embed (left s t) c))=(a (key c)).map (relabel (left s t)) := by
  change union a b (left s t c.state,c.x.head,c.r.head,c.w.head)=_
  simp [union,left,key,c.state.isLt]

theorem right_union {s t} (a : Control s) (b : Control t) (c : Config t) :
    union a b (key (embed (right s t) c))=(b (key c)).map (relabel (right s t)) := by
  change union a b (right s t c.state,c.x.head,c.r.head,c.w.head)=_
  have hn : ¬ s+1+c.state.val<s+1 := by omega
  simp [union,right,key,hn]

theorem include_run {s t} {a : Control s} {b : Control t} (lift : State s→State t)
    (keep : ∀ c : Config s,b (key (embed lift c))=(a (key c)).map (relabel lift))
    {n c z} (h : Runs a n c z) : Runs b n (embed lift c) (embed lift z) := by
  apply mapped_run _ _ h
  intro v v' hv
  cases e:a (key v) with
  | none=>simp [step,e] at hv
  | some act=>
    simp only [step,e,Option.map_some,Option.some.injEq] at hv
    subst v'
    simp only [step,keep,e,Option.map_some]
    rfl

abbrev Heads := Cell×Cell×Cell
def heads {s} (c : Config s) : Heads := (c.x.head,c.r.head,c.w.head)
def readData (v : Data) : Heads := (top v.x,top v.r,top v.w)

theorem headData {s} {c : Config s} {v : Data} (h : tapeMatch c v) : heads c=readData v :=
  congrArg₂ Prod.mk (head_eq h.1) (congrArg₂ Prod.mk (head_eq h.2.1) (head_eq h.2.2.1))

def wrap {s} (body : Control s) (entry : Heads→Option (State s)) (repeatBody : Bool) :
    Control (s+1) := fun (q,x,r,w)=>
  if h:q.val=0 then
    (entry (x,r,w)).map (fun z=>jump z.succ x r w)
  else
    let k:State s:=⟨q.val-1,by have:=q.isLt;omega⟩
    match body (k,x,r,w) with
    | some i=>some (relabel Fin.succ i)
    | none=>if repeatBody then some (jump 0 x r w) else none

theorem inner {s} (body : Control s) (entry : Heads→Option (State s)) (repeatBody : Bool) (c : Config s) :
    wrap body entry repeatBody (key (embed Fin.succ c))=
    match body (key c) with
    | some act=>some (relabel Fin.succ act)
    | none=>if repeatBody then some (jump 0 c.x.head c.r.head c.w.head) else none := by
  change wrap body entry repeatBody (c.state.succ,c.x.head,c.r.head,c.w.head)=_
  simp [wrap,key]

theorem enter {s} (body : Control s) (entry : Heads→Option (State s)) (repeatBody : Bool)
    (c : Config (s+1)) (zero : c.state=0) : wrap body entry repeatBody (key c)=
    (entry (heads c)).map (fun z=>jump z.succ c.x.head c.r.head c.w.head) := by
  change wrap _ _ _ (c.state,c.x.head,c.r.head,c.w.head)=_
  rw [zero];rfl

theorem wrap_run {s} (body : Control s) (entry : Heads→Option (State s)) (repeatBody : Bool)
    {n c z} (run : Runs body n c z) :
    Runs (wrap body entry repeatBody) n (embed Fin.succ c) (embed Fin.succ z) := by
  apply mapped_run _ _ run
  intro v v' hv
  cases e:body (key v) with
  | none=>simp [step,e] at hv
  | some act=>
    simp only [step,e,Option.map_some,Option.some.injEq] at hv
    subst v'
    simp only [step,inner,e,Option.map_some]
    rfl

def enterAt {s t} (q : State t) (c : Config s) : Config t := ⟨q,c.x,c.r,c.w,c.outRev⟩

private theorem guard_step {s} (body : Control s) (entry : Heads→Option (State s)) (repeatBody : Bool)
    (c : Config (s+1)) (zero : c.state=0) {q : State s} (decision : entry (heads c)=some q) :
    step (wrap body entry repeatBody) c=some (enterAt q.succ c) := by
  simp only [step,enter _ _ _ c zero,decision,Option.map_some]
  rfl

def chooseEntry {s t} (test : Heads→Bool) (h : Heads) : Option (State (states s t)) :=
  some (if test h then left s t 0 else right s t 0)

def choose (test : Heads→Bool) (a b : Routine) : Routine :=
  ⟨_,wrap (union a.control b.control) (chooseEntry test) false⟩

private theorem branch_ok {s t} {g : Control s} {h : Control t} (f : State s→State t)
    (keep : ∀ c : Config s,h (key (embed f c))=(g (key c)).map (relabel f))
    (entry : Heads→Option (State t)) {n x y}
    (hits : entry (readData x)=some (f 0)) (ok : Contract ⟨s,g⟩ n x y) :
    Contract ⟨_,wrap h entry false⟩ (n+1) x y := by
  intro c hz rep
  have one:=guard_step h entry false c hz ((congrArg entry (headData rep)).trans hits)
  obtain ⟨z,run,stop,ended⟩:=ok (enterAt 0 c) rfl rep
  have p:=wrap_run h entry false (include_run f keep run)
  refine ⟨embed Fin.succ (embed f z),.more one p,?_,ended⟩
  change wrap h entry false (key (embed Fin.succ (embed f z)))=none
  change g (key z)=none at stop
  rw [inner,keep,stop,Option.map_none]
  rfl

theorem choose_true (test : Heads→Bool) (a b : Routine) {n x y} (ht : test (readData x)=true)
    (run : Contract a n x y) : Contract (choose test a b) (n+1) x y := by
  exact branch_ok (left a.s b.s) (left_union a.control b.control) (chooseEntry test)
    (by simp [chooseEntry,ht]) run

theorem choose_false (test : Heads→Bool) (a b : Routine) {n x y} (ht : test (readData x)=false)
    (run : Contract b n x y) : Contract (choose test a b) (n+1) x y := by
  exact branch_ok (right a.s b.s) (right_union a.control b.control) (chooseEntry test)
    (by simp [chooseEntry,ht]) run

def whileEntry (s : ℕ) (test : Heads→Bool) (h : Heads) : Option (State s) :=
  if test h then some 0 else none

def loop (test : Heads→Bool) (p : Routine) : Routine :=
  ⟨_,wrap p.control (whileEntry p.s test) true⟩

inductive Iterates (test : Heads→Bool) (p : Routine) : ℕ→Data→Data→Prop where
  | done (x) : test (readData x)=false→Iterates test p 0 x x
  | more {x y z n m} : test (readData x)=true→Contract p n x y→Iterates test p m y z→
    Iterates test p (n+(m+2)) x z

theorem loop_ok (test : Heads→Bool) (p : Routine) {n x y} (h : Iterates test p n x y) :
    Contract (loop test p) n x y := by
  induction h with
  | done x stop=>
    intro c zero same
    change Config (p.s+1) at c
    refine ⟨c,.done c,?_,same⟩
    change wrap p.control (whileEntry p.s test) true (key c)=_
    rw [enter _ _ _ c zero]
    have t : test (heads c)=false := (congrArg test (headData same)).trans stop
    have e : whileEntry p.s test (heads c)=none := by simp [whileEntry,t]
    exact congrArg (Option.map (fun z=>jump z.succ c.x.head c.r.head c.w.head)) e
  | more yes run rest ih=>
    rename_i x y z n m
    intro c zero rep
    let entry:=whileEntry p.s test
    have one:=guard_step p.control entry true c zero (show entry (heads c)=some 0 by rw [headData rep];simp [entry,whileEntry,yes])
    obtain ⟨d,path,stop,endrep⟩:=run (enterAt 0 c) rfl rep
    have body:=wrap_run p.control entry true path
    have ret : step (wrap p.control entry true) (embed Fin.succ d)=some (enterAt 0 d) := by
      simp only [step,inner,stop,ite_true,Option.map_some]
      rfl
    obtain ⟨e,tail,halt,final⟩:=ih (enterAt 0 d) rfl endrep
    refine ⟨e,?_,halt,final⟩
    have all := Runs.more one (body.append (Runs.more ret tail))
    exact (show n+(m+1)+1=n+(m+2) by omega) ▸ all

end MostLikelyDelaunay.TMBranch
