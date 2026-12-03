-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMLink
import MostLikelyDelaunay.Registers

namespace MostLikelyDelaunay.RegisterLink
open Registers TMTable TMLink StackTape

def renameFrame {s t k} (u : State s→State t) (f : Frame s k) : Frame t k := ⟨u f.state,f.words,f.outRev⟩
def renameInst {s t k} (u : State s→State t) (i : Instruction s k) : Instruction t k := ⟨u i.next,i.ops,i.emit⟩

def link {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) : Code (states s t) k :=
  fun q heads=>if small:q.val<s+1 then
    let p:State s:=⟨q.val,small⟩
    match g p heads with
    | none=>some ⟨right s t (exit p),fun _=>.keep,none⟩
    | some i=>some (renameInst (left s t) i)
  else
    let p:State t:=⟨q.val-(s+1),by have:=q.isLt;unfold states at this;omega⟩
    (h p heads).map (renameInst (right s t))

theorem left_code {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) (f : Frame s k) :
    action (link g h exit) (renameFrame (left s t) f)=
    match action g f with
    | none=>some ⟨right s t (exit f.state),fun _=>.keep,none⟩
    | some i=>some (renameInst (left s t) i) := by
  change link g h exit (left s t f.state) (fun j=>top (f.words j))=_
  simp [link,left,action,f.state.isLt]

theorem right_code {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) (f : Frame t k) :
    action (link g h exit) (renameFrame (right s t) f)=(action h f).map (renameInst (right s t)) := by
  have hn : ¬s+1+f.state.val<s+1 :=by omega
  change link g h exit (right s t f.state) (fun j=>top (f.words j))=_
  simp [link,right,action,hn]

theorem left_steps {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) {n a b}
    (run : Steps g n a b) :
    Steps (link g h exit) n (renameFrame (left s t) a) (renameFrame (left s t) b) := by
  induction run with
  | done=>exact .done _
  | more ha _ ih=>
    apply Steps.more (i:=renameInst (left s t) _)
    · rw [left_code,ha]
    · exact ih

theorem right_steps {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) {n a b}
    (run : Steps h n a b) :
    Steps (link g h exit) n (renameFrame (right s t) a) (renameFrame (right s t) b) := by
  induction run with
  | done=>exact .done _
  | more ha _ ih=>
    apply Steps.more (i:=renameInst (right s t) _)
    · rw [right_code,ha];rfl
    · exact ih

theorem append {s k} (g : Code s k) {a b c n m} (first : Steps g n a b) (second : Steps g m b c) :
    Steps g (n+m) a c := by
  induction first with
  | done=>simpa using second
  | more go _ ih=>rw [Nat.succ_add];exact .more go (ih second)

theorem enter_next {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) (f : Frame s k)
    (stop : action g f=none) :
    Steps (link g h exit) 1 (renameFrame (left s t) f) (renameFrame (right s t) (renameFrame exit f)) := by
  exact .more (i:=⟨right s t (exit f.state),fun _=>.keep,none⟩) (by rw [left_code,stop]) (.done _)

theorem sequence {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) {n m a b z}
    (first : Steps g n a b) (stop : action g b=none) (second : Steps h m (renameFrame exit b) z) :
    Steps (link g h exit) (n+m+1) (renameFrame (left s t) a) (renameFrame (right s t) z) := by
  have p:=append _ (left_steps g h exit first) (append _ (enter_next g h exit b stop) (right_steps g h exit second))
  exact (show n+(1+m)=n+m+1 by omega) ▸ p

theorem finish {s t k} (g : Code s k) (h : Code t k) (exit : State s→State t) (z : Frame t k)
    (stop : action h z=none) : action (link g h exit) (renameFrame (right s t) z)=none := by
  rw [right_code,stop,Option.map_none]

end MostLikelyDelaunay.RegisterLink
