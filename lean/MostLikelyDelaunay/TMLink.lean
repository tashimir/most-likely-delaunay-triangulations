-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMTable

namespace MostLikelyDelaunay.TMLink
open WordMachine TMTable

def states (s t : ℕ) := s+t+1
def left (s t : ℕ) (q : State s) : State (states s t) := ⟨q.val,by have:=q.isLt;unfold states;omega⟩
def right (s t : ℕ) (q : State t) : State (states s t) := ⟨s+1+q.val,by have:=q.isLt;unfold states;omega⟩

def relabel {s t} (f : State s→State t) (a : Action s) : Action t :=
  ⟨f a.next,a.x,a.r,a.w,a.emit⟩

def embed {s t} (f : State s→State t) (c : Config s) : Config t :=
  ⟨f c.state,c.x,c.r,c.w,c.outRev⟩

def restart {s t} (c : Config s) : Config t := ⟨0,c.x,c.r,c.w,c.outRev⟩

def jump {t} (q : State t) (x r w : Cell) : Action t :=
  ⟨q,⟨x,.stay⟩,⟨r,.stay⟩,⟨w,.stay⟩,none⟩

def link {s t} (g : Control s) (h : Control t) : Control (states s t) :=
  fun ⟨q,x,r,w⟩=>
    if hp:q.val<s+1 then
      match g (⟨q.val,hp⟩,x,r,w) with
      | none=>some (jump (right s t 0) x r w)
      | some a=>some (relabel (left s t) a)
    else
      let z:State t:=⟨q.val-(s+1),by have:=q.isLt;unfold states at this;omega⟩
      (h (z,x,r,w)).map (relabel (right s t))

theorem left_action {s t} (g : Control s) (h : Control t) (c : Config s) :
    link g h (key (embed (left s t) c))=
      match g (key c) with
      | none=>some (jump (right s t 0) c.x.head c.r.head c.w.head)
      | some a=>some (relabel (left s t) a) := by
  change link g h (left s t c.state,c.x.head,c.r.head,c.w.head)=_
  simp [link,left,key,c.state.isLt]

theorem right_action {s t} (g : Control s) (h : Control t) (c : Config t) :
    link g h (key (embed (right s t) c))=(h (key c)).map (relabel (right s t)) := by
  change link g h (right s t c.state,c.x.head,c.r.head,c.w.head)=_
  have hn : ¬ s+1+c.state.val<s+1 := by omega
  simp [link,right,key,hn]

theorem left_step {s t} (g : Control s) (h : Control t) {c z : Config s}
    (go : step g c=some z) :
    step (link g h) (embed (left s t) c)=some (embed (left s t) z) := by
  cases eq:g (key c) with
  | none=>simp [step,eq] at go
  | some a=>
    simp only [step,eq,Option.map_some,Option.some.injEq] at go
    subst z
    simp only [step,left_action,eq,Option.map_some]
    rfl

theorem right_step {s t} (g : Control s) (h : Control t) {c z : Config t}
    (go : step h c=some z) :
    step (link g h) (embed (right s t) c)=some (embed (right s t) z) := by
  cases eq:h (key c) with
  | none=>simp [step,eq] at go
  | some a=>
    simp only [step,eq,Option.map_some,Option.some.injEq] at go
    subst z
    simp only [step,right_action,eq,Option.map_some]
    rfl

theorem transfer {s t} (g : Control s) (h : Control t) (c : Config s)
    (halt : g (key c)=none) :
    step (link g h) (embed (left s t) c)=some (embed (right s t) (restart c)) := by
  simp only [step,left_action,halt,Option.map_some]
  rfl

theorem mapped_run {s t} {g : Control s} {h : Control t} (f : Config s→Config t)
    (forward : ∀ c c',step g c=some c' → step h (f c)=some (f c'))
    {n c z} (run : Runs g n c z) : Runs h n (f c) (f z) := by
  induction run with
  | done=>exact .done _
  | more go _ ih=>exact .more (forward _ _ go) ih

theorem sequence {s t} (g : Control s) (h : Control t) {a b c m z}
    (first : Runs g a c m) (halt : g (key m)=none)
    (second : Runs h b (restart m) z) :
    Runs (link g h) (a+(b+1)) (embed (left s t) c) (embed (right s t) z) := by
  exact (mapped_run _ (fun _ _=>left_step g h) first).append
    (.more (transfer g h m halt) (mapped_run _ (fun _ _=>right_step g h) second))

theorem sequence_done {s t} (g : Control s) (h : Control t) {z}
    (halt : h (key z)=none) : link g h (key (embed (right s t) z))=none := by
  rw [right_action,halt,Option.map_none]

theorem fits_clock (C d a b : ℕ) :
    C*(a+b+1)^d≤(a+b+2)^(C+d) := by
  rw [pow_add]
  apply Nat.mul_le_mul
  · exact (Nat.lt_two_pow_self (n:=C)).le.trans (Nat.pow_le_pow_left (by omega) C)
  · exact Nat.pow_le_pow_left (by omega) d

theorem execute_bounded {s} (g : Control s) (C d : ℕ) (x r : Word) {n z}
    (run : Runs g n (start (compile g (C+d)) x r) z) (halt : g (key z)=none)
    (bound : n≤C*(x.length+r.length+1)^d) :
    (execute (compile g (C+d)) x r).val=z.outRev.reverse :=
  run_clock g (C+d) x r run halt (bound.trans (fits_clock ..))

end MostLikelyDelaunay.TMLink
