-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PrecisionWords
import MostLikelyDelaunay.ForestEquality

namespace MostLikelyDelaunay.BuildCircuit
open WordMachine CompilePair

structure Wire where
  val : Word → Word
  machine : Machine
  correct : ∀ w,(execute machine w []).val=val w

private def copyPass : GraphScan.Pass 0 where
  move _ b:=(0,some b)
  finish _:=none

private theorem copied (w : Word) : GraphScan.scan copyPass 0 w=w := by
  induction w with
  | nil=>rfl
  | cons b w ih=>exact congrArg (b::·) ih

def input : Wire := ⟨id,GraphScan.machine copyPass,
  fun w=>(GraphScan.execute_scan _ _ _).trans (copied w)⟩

def part (b : Bool) := GraphScan.scan (project b) 0

theorem proj (b : Bool) (x y : Word) : part b (pairWord x y)=if b then x else y :=
  (GraphScan.execute_scan _ _ []).symm.trans (project_ok b x y)

def Wire.side (x : Wire) (b : Bool) : Wire where
  val w:=part b (x.val w)
  machine:=PrecisionWords.get b x.machine
  correct w:=by rw [PrecisionWords.get,Compose.exact_result,x.correct,GraphScan.execute_scan];rfl

abbrev Wire.L (x : Wire) := x.side true
abbrev Wire.R (x : Wire) := x.side false

def Wire.pair (x y : Wire) : Wire where
  val w:=pairWord (x.val w) (y.val w)
  machine:=PrecisionWords.mk x.machine y.machine
  correct w:=by rw [PrecisionWords.mk_ok,x.correct,y.correct]

def Wire.apply (x : Wire) (m : Machine) : Wire where
  val w:=(execute m (x.val w) []).val
  machine:=Compose.machine x.machine m
  correct w:=by rw [Compose.exact_result,x.correct]

def Wire.test (a b yes no : Wire) : Wire where
  val w:=if a.val w=b.val w then yes.val w else no.val w
  machine:=CompileSelect.choose (CompileFirst.binary a.machine b.machine ForestEquality.machine)
    yes.machine no.machine
  correct w:=by
    have test : (execute (CompileFirst.binary a.machine b.machine ForestEquality.machine) w []).val=
        CompileUnary.flag (decide (a.val w=b.val w)) := by
      rw [CompileFirst.run_binary,a.correct,b.correct,ForestEquality.exact_eq]
    rw [CompileSelect.selected _ _ _ _ _ test,yes.correct,no.correct]
    simp

theorem val_input (w : Word) : input.val w=w := rfl
theorem val_side (x : Wire) (b : Bool) (w : Word) : (x.side b).val w=part b (x.val w) := rfl
theorem val_pair (x y : Wire) (w : Word) : (x.pair y).val w=pairWord (x.val w) (y.val w) := rfl
theorem val_apply (x : Wire) (m : Machine) (w : Word) : (x.apply m).val w=(execute m (x.val w) []).val := rfl
theorem val_test (a b yes no : Wire) (w : Word) :
    (a.test b yes no).val w=if a.val w=b.val w then yes.val w else no.val w := rfl

end MostLikelyDelaunay.BuildCircuit
