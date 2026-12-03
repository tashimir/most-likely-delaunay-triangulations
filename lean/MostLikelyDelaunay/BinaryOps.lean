-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.LayoutCode
import MostLikelyDelaunay.PackedAdd
import MostLikelyDelaunay.PackedBase

namespace MostLikelyDelaunay.BinaryOps
open WordMachine LayoutCode
open Fold (call invoke halves side)
open CompileUnary (flag)

structure N where
  n : ℕ
  deriving DecidableEq, Inhabited

instance : Rep N := ⟨fun x => x.n.bits⟩

theorem injectN : Function.Injective (@enc N _) := by
  rintro ⟨x⟩ ⟨y⟩ h
  change x.bits = y.bits at h
  have eq := congrArg PackedAdd.value h
  simpa only [PackedAdd.read_bits] using congrArg N.mk (by simpa only [PackedAdd.read_bits] using eq : x=y)

def plus : Op (N×N) N where
  val p := ⟨p.1.n+p.2.n⟩
  tm := call (side true) (side false) PackedAdd.machine
  run p := by
    rw [invoke]
    change (execute _ (execute _ (CompilePair.pairWord _ _) []).val
      (execute _ (CompilePair.pairWord _ _) []).val).val=_
    rw [halves,halves]
    exact PackedAdd.add_ok _ _

def leOp : Op (N×N) Bool where
  val p := decide (p.1.n≤p.2.n)
  tm := call (side true) (side false) GraphCompare.machine
  run p := by
    rw [invoke]
    change (execute _ (execute _ (CompilePair.pairWord _ _) []).val
      (execute _ (CompilePair.pairWord _ _) []).val).val=_
    rw [halves,halves]
    exact GraphCompare.execute_threshold _ _

def branch [Rep α] [Rep β] (p : Op α Bool) (l r : Op α β) : Op α β where
  val x := if p.val x then l.val x else r.val x
  tm := CompileSelect.choose p.tm l.tm r.tm
  run x := by
    rw [CompileSelect.selected _ _ _ _ (p.val x) (p.run x), l.run, r.run]
    cases p.val x <;> rfl

end MostLikelyDelaunay.BinaryOps
