-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.CompilePair
import MostLikelyDelaunay.Compose
import MostLikelyDelaunay.KeepLeft
import MostLikelyDelaunay.EmptyMachine
import MostLikelyDelaunay.FaceCostLanguage

namespace MostLikelyDelaunay.CompileStructural
open WordMachine FaceCost
open CompilePair (pairWord)

abbrev Encoding (α : Type) := α → Word

def prod (a : Encoding α) (b : Encoding β) : Encoding (α × β) :=
  fun x => pairWord (a x.1) (b x.2)

structure Native [Width α] [Width β] (a : Encoding α) (b : Encoding β)
    (f : Code α β) where
  machine : Machine
  correct : ∀ x, (execute machine (a x) []).val = b (f.val x)

variable {α β γ : Type} [Width α] [Width β] [Width γ]
variable {a : Encoding α} {b : Encoding β} {c : Encoding γ}

private def copyPass : GraphScan.Pass 0 where
  move _ t := (0,some t)
  finish _ := none

private theorem copyBits (x : Word) : GraphScan.scan copyPass 0 x = x := by
  induction x with
  | nil => rfl
  | cons t ts ih => exact congrArg (t :: ·) ih

def identity (a : Encoding α) : Native a a Code.idC where
  machine := GraphScan.machine copyPass
  correct x := (GraphScan.execute_scan _ _ _).trans (copyBits (a x))

def fixed (a : Encoding α) (b : Encoding β) (u : β) : Native a b (Code.constC u) where
  machine := EmptyMachine.fixed (b u)
  correct x := EmptyMachine.fixed_ok (b u) (a x) []

def first (a : Encoding α) (b : Encoding β) : Native (prod a b) a Code.fstC where
  machine := GraphScan.machine (CompilePair.project true)
  correct x := CompilePair.project_ok true (a x.1) (b x.2)

def second (a : Encoding α) (b : Encoding β) : Native (prod a b) b Code.sndC where
  machine := GraphScan.machine (CompilePair.project false)
  correct x := CompilePair.project_ok false (a x.1) (b x.2)

def compose {f : Code β γ} {g : Code α β} (nf : Native b c f) (ng : Native a b g) :
    Native a c (Code.compose f g) where
  machine := Compose.machine ng.machine nf.machine
  correct x := by rw [Compose.exact_result, ng.correct, nf.correct]; rfl

def pair {f : Code α β} {g : Code α γ} (nf : Native a b f) (ng : Native a c g) :
    Native a (prod b c) (Code.pair f g) where
  machine := KeepLeft.machine ng.machine
    (Compose.machine nf.machine CompilePair.join)
  correct x := by
    rw [KeepLeft.exact_result, ng.correct, Compose.exact_result,
      nf.correct, CompilePair.join_ok]
    rfl

def left {f : Code α (β × γ)} (nf : Native a (prod b c) f) :
    Native a b (Code.left f) := compose (first b c) nf

def right {f : Code α (β × γ)} (nf : Native a (prod b c) f) :
    Native a c (Code.right f) := compose (second b c) nf

end MostLikelyDelaunay.CompileStructural
