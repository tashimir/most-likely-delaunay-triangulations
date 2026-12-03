-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Registers

namespace MostLikelyDelaunay.RegisterCall
open WordMachine StackTape Registers

private def save : Cell→Op
  | some b=>.push b
  | none=>.keep

private def add (a : Cell) (w : Word) := a.toList++w

private theorem save_apply (a : Cell) (w : Word) : (save a).apply w=add a w := by
  cases a <;> rfl

def instruction {s k} (i : Instruction s k) : Instruction s (k+1) :=
  ⟨i.next,Fin.lastCases (save i.emit) i.ops,none⟩

def capture {s k} (g : Code s k) : Code s (k+1) := fun q hs=>
  (g q (fun j=>hs j.castSucc)).map instruction

def store {s k} (f : Frame s k) (extra external : Word) : Frame s (k+1) :=
  ⟨f.state,Fin.lastCases extra f.words,external⟩

theorem action_store {s k} (g : Code s k) (f : Frame s k) (extra external : Word) :
    action (capture g) (store f extra external)=(action g f).map instruction := by
  simp [action,capture,store]

theorem advance_store {s k} (i : Instruction s k) (f : Frame s k) (extra external : Word) :
    advance (store f extra external) (instruction i)=
      store (advance f i) (add i.emit extra) external := by
  dsimp only [advance,store,instruction]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun l=>?_) j
  · simpa only [Fin.lastCases_last] using save_apply i.emit extra
  · simp only [Fin.lastCases_castSucc]

theorem path {s k} {g : Code s k} {n f z} (h : Steps g n f z) (extra external : Word) :
    ∃ u,z.outRev=u++f.outRev ∧
      Steps (capture g) n (store f extra external) (store z (u++extra) external) := by
  induction h generalizing extra with
  | done=>exact ⟨[],rfl,.done _⟩
  | @more n f i z act _ ih=>
    obtain ⟨u,hu,run⟩:=ih (add i.emit extra)
    refine ⟨u++i.emit.toList,?_,?_⟩
    · rw [hu,List.append_assoc]
      cases e:i.emit <;> simp [advance,e]
    · apply Steps.more (i:=instruction i)
      · rw [action_store,act];rfl
      · rw [advance_store,List.append_assoc]
        exact run

theorem halt_iff {s k} (g : Code s k) (f : Frame s k) (extra external : Word) :
    action (capture g) (store f extra external)=none ↔ action g f=none := by
  simp [action_store]

private def pair {k} {α : Type} (w : Fin k→α) (src dst : α) : Fin (k+2)→α :=
  Fin.lastCases dst (Fin.lastCases src w)

def reverseOnto (k : ℕ) : Code 1 (k+2) := fun _ heads=>
  (heads ((Fin.last k).castSucc)).map fun b=>
    ⟨0,pair (fun _=>.keep) .pop (.push b),none⟩

def buffers {k} (w : Fin k→Word) (src dst out : Word) : Frame 1 (k+2) :=
  ⟨0,pair w src dst,out⟩

theorem reverse_output {k} (w : Fin k→Word) (src dst out : Word) :
    Steps (reverseOnto k) src.length (buffers w src dst out) (buffers w [] (src.reverse++dst) out) := by
  induction src generalizing dst with
  | nil=>exact .done _
  | cons b bs ih=>
    let i : Instruction 1 (k+2):=⟨0,pair (fun _=>.keep) .pop (.push b),none⟩
    have one : action (reverseOnto k) (buffers w (b::bs) dst out)=some i := by
      simp [action,reverseOnto,buffers,pair,top,i]
    have next : advance (buffers w (b::bs) dst out) i=buffers w bs (b::dst) out := by
      dsimp only [advance,i,buffers]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun l=>?_) j
      · simp [pair,Op.apply]
      · refine Fin.lastCases ?_ (fun t=>?_) l <;> simp [pair,Op.apply]
    apply Steps.more one
    rw [next]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (b::dst)

theorem reverse_halts {k} (w : Fin k→Word) (dst out : Word) :
    action (reverseOnto k) (buffers w [] dst out)=none := by
  simp [action,reverseOnto,buffers,pair,top]

end MostLikelyDelaunay.RegisterCall
