-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.StackTape
import MostLikelyDelaunay.TMTable

namespace MostLikelyDelaunay.Stacks
open WordMachine StackTape TMTable

structure Instruction (s : ℕ) where
  next : State s
  x : Op
  r : Op
  w : Op
  emit : Cell

abbrev Code (s : ℕ) := Key s→Option (Instruction s)

structure Frame (s : ℕ) where
  state : State s
  x : Word
  r : Word
  w : Word
  outRev : Word

def frameKey {s} (f : Frame s) : Key s := (f.state,top f.x,top f.r,top f.w)
def advance {s} (f : Frame s) (i : Instruction s) : Frame s :=
  ⟨i.next,i.x.apply f.x,i.r.apply f.r,i.w.apply f.w,match i.emit with | none=>f.outRev | some b=>b::f.outRev⟩

def size (s : ℕ) := s+27*(s+1)
def live {s} (q : State s) : State (size s) := ⟨q.val,by have:=q.isLt;unfold size;omega⟩
private def digit : Cell→ℕ | none=>0 | some false=>1 | some true=>2
private def undigit (n : ℕ) : Cell := if n=0 then none else some (decide (n=2))
private theorem small (a : Cell) : digit a<3 := by cases a with | none=>decide | some b=>cases b <;> decide
private theorem inverse (a : Cell) : undigit (digit a)=a := by cases a with | none=>rfl | some b=>cases b <;> rfl

def paused {s} (q : State s) (x r w : Cell) : State (size s) :=
  ⟨s+1+27*q.val+9*digit x+3*digit r+digit w,by
    have:=q.isLt;have:=small x;have:=small r;have:=small w;unfold size;omega⟩

def resumeKey (s : ℕ) (q : State (size s)) : Key s :=
  let t:=q.val-(s+1)
  (⟨(t/27)%(s+1),Nat.mod_lt _ (by omega)⟩,undigit (t/9%3),undigit (t/3%3),undigit (t%3))

theorem resume_paused {s} (q : State s) (x r w : Cell) :
    resumeKey s (paused q x r w)=(q,x,r,w) := by
  have h:=q.isLt;have hx:=small x;have hr:=small r;have hw:=small w
  unfold resumeKey paused
  dsimp only
  apply Prod.ext
  · apply Fin.ext
    dsimp only
    rw [show (s+1+27*q.val+9*digit x+3*digit r+digit w-(s+1))/27=q.val by omega,
        Nat.mod_eq_of_lt h]
  · rw [show (s+1+27*q.val+9*digit x+3*digit r+digit w-(s+1))/9%3=digit x by omega,
    show (s+1+27*q.val+9*digit x+3*digit r+digit w-(s+1))/3%3=digit r by omega,
    show (s+1+27*q.val+9*digit x+3*digit r+digit w-(s+1))%3=digit w by omega]
    simp only [inverse]

def control {s} (g : Code s) (k : Key (size s)) : Option (Action (size s)) :=
  if h:k.1.val<s+1 then
    (g (⟨k.1.val,h⟩,k.2)).map (fun i=>
      ⟨paused i.next (pending i.x) (pending i.r) (pending i.w),
       first k.2.1 i.x,first k.2.2.1 i.r,first k.2.2.2 i.w,i.emit⟩)
  else
    let z:=resumeKey s k.1
    some ⟨live z.1,finish k.2.1 z.2.1,finish k.2.2.1 z.2.2.1,finish k.2.2.2 z.2.2.2,none⟩

def Encodes {s} (c : Config (size s)) (f : Frame s) :=
  c.state=live f.state ∧ Represents c.x f.x ∧ Represents c.r f.r ∧
  Represents c.w f.w ∧ c.outRev=f.outRev

private theorem key_live {s} {c : Config (size s)} {f : Frame s} (h : Encodes c f) :
    key c=(live f.state,top f.x,top f.r,top f.w) :=
  congrArg₂ Prod.mk h.1 (congrArg₂ Prod.mk (head_eq h.2.1)
    (congrArg₂ Prod.mk (head_eq h.2.2.1) (head_eq h.2.2.2.1)))

theorem halt {s} {c : Config (size s)} {f : Frame s} (g : Code s)
    (h : Encodes c f) (z : g (frameKey f)=none) : control g (key c)=none := by
  rw [key_live h]
  unfold control
  split
  next=>change Option.map _ (g (frameKey f))=none;rw [z];rfl
  next no=>exact False.elim (no f.state.isLt)

theorem two {s} {c : Config (size s)} {f : Frame s} (g : Code s)
    (h : Encodes c f) {i : Instruction s} (z : g (frameKey f)=some i) :
    ∃ c',Runs (control g) 2 c c' ∧ Encodes c' (advance f i) := by
  let q:=paused i.next (pending i.x) (pending i.r) (pending i.w)
  let a:Action (size s):=⟨q,first c.x.head i.x,first c.r.head i.r,first c.w.head i.w,i.emit⟩
  let d:=c.next (pack (key c) a)
  let b:Action (size s):=⟨live i.next,finish d.x.head (pending i.x),finish d.r.head (pending i.r),
    finish d.w.head (pending i.w),none⟩
  let e:=d.next (pack (key d) b)
  have one : control g (key c)=some a := by
    change control g (c.state,c.x.head,c.r.head,c.w.head)=some a
    rw [h.1]
    unfold control
    split
    case isFalse bad=>exact False.elim (bad f.state.isLt)
    have zz : g (f.state,c.x.head,c.r.head,c.w.head)=some i := by
      rw [head_eq h.2.1,head_eq h.2.2.1,head_eq h.2.2.2.1];exact z
    change Option.map _ (g (f.state,c.x.head,c.r.head,c.w.head))=some a
    rw [zz];rfl
  have no : ¬q.val<s+1 := by dsimp [q,paused];omega
  have twice : control g (key d)=some b := by
    change control g (q,d.x.head,d.r.head,d.w.head)=some b
    unfold control
    split
    case isTrue bad=>exact False.elim (no bad)
    rw [show resumeKey s q=_ from resume_paused ..]
  refine ⟨e,.more (by unfold step;rw [one];rfl) (.more (by unfold step;rw [twice];rfl) (.done _)),rfl,
    two_steps c.x f.x h.2.1 i.x,two_steps c.r f.r h.2.2.1 i.r,
    two_steps c.w f.w h.2.2.2.1 i.w,?_⟩
  change (match i.emit with | none=>c.outRev | some v=>v::c.outRev)=_
  rw [h.2.2.2.2]
  rfl

inductive Steps {s} (g : Code s) : ℕ→Frame s→Frame s→Prop where
  | done (f : Frame s) : Steps g 0 f f
  | more {n f i z} : g (frameKey f)=some i → Steps g n (advance f i) z → Steps g (n+1) f z

theorem simulate_steps {s} (g : Code s) {n : ℕ} {f z : Frame s} (h : Steps g n f z)
    {c : Config (size s)} (hc : Encodes c f) :
    ∃ d,Runs (control g) (2*n) c d ∧ Encodes d z := by
  induction h generalizing c with
  | done=>exact ⟨c,.done c,hc⟩
  | more step rest ih=>
    obtain ⟨d,hd,enc⟩:=two g hc step
    obtain ⟨e,he,enc'⟩:=ih enc
    exact ⟨e,by simpa only [Nat.mul_succ,Nat.add_comm 2] using hd.append he,enc'⟩

def initial (s : ℕ) (x r : Word) : Frame s := ⟨0,x,r,[],[]⟩

theorem execute_stack {s} (g : Code s) (d : ℕ) (x r : Word) {n z}
    (path : Steps g n (initial s x r) z) (stop : g (frameKey z)=none)
    (budget : 2*n≤(x.length+r.length+2)^d) :
    (execute (compile (control g) d) x r).val=z.outRev.reverse := by
  have h : Encodes (start (compile (control g) d) x r) (initial s x r) :=
    ⟨rfl,load_rep _,load_rep _,load_rep _,rfl⟩
  obtain ⟨c,route,rep⟩:=simulate_steps g path h
  exact (run_clock _ _ _ _ route (halt g rep stop) budget).trans (congrArg List.reverse rep.2.2.2.2)

end MostLikelyDelaunay.Stacks
