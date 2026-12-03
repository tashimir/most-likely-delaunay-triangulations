-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.StackTape
import MostLikelyDelaunay.TMTable

namespace MostLikelyDelaunay.Registers
open WordMachine StackTape TMTable

structure Instruction (s k : ℕ) where
  next : State s
  ops : Fin k→Op
  emit : Cell

abbrev Code (s k : ℕ) := State s→(Fin k→Cell)→Option (Instruction s k)

structure Frame (s k : ℕ) where
  state : State s
  words : Fin k→Word
  outRev : Word

def advance {s k} (f : Frame s k) (i : Instruction s k) : Frame s k :=
  ⟨i.next,fun j=>(i.ops j).apply (f.words j),match i.emit with | none=>f.outRev | some b=>b::f.outRev⟩

def action {s k} (g : Code s k) (f : Frame s k) := g f.state (fun j=>top (f.words j))

inductive Steps {s k} (g : Code s k) : ℕ→Frame s k→Frame s k→Prop where
  | done (f : Frame s k) : Steps g 0 f f
  | more {n f i z} : action g f=some i → Steps g n (advance f i) z → Steps g (n+1) f z

end MostLikelyDelaunay.Registers
