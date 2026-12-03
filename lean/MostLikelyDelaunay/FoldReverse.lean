-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.Fold

import MostLikelyDelaunay.FrontEndpoint

namespace MostLikelyDelaunay.FoldReverse
open WordMachine CompilePair CompileLists CompileStructural Fold
open FaceCost (P)

def swapJoin := FrontEndpoint.switch CompilePair.join
theorem swapped (x y : Word) : (execute swapJoin x y).val=pairWord y x := by
  rw [swapJoin,FrontEndpoint.switch_exact,join_ok]

def width : P := .plus (.times (.k 2) .var) (.k 1)

private def putEmpty : GraphScan.Pass 0 where
  move _ b:=(0,some b)
  finish _:=none

private theorem copy (w : Word) : GraphScan.scan putEmpty 0 w=w := by
  induction w with
  | nil=>rfl
  | cons a w ih=>exact congrArg (a::·) ih

def init := call (EmptyMachine.fixed []) (GraphScan.machine putEmpty) CompilePair.join
def machine := thenDo init (Fold.machine swapJoin width)

theorem pack_reverse (a : Encoding α) (xs : List α) : (pack a xs.reverse).length=(pack a xs).length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.reverse_cons,pack_append,List.length_append,ih]
    change _=(TMRegisterScan.record (a x)++pack a xs).length
    rw [List.length_append]
    simp [pack,Nat.add_comm]

private theorem reversed (xs ys : List α) : xs.foldl (fun zs z=>z::zs) ys=xs.reverse++ys := by
  induction xs generalizing ys with
  | nil=>rfl
  | cons x xs ih=>simp [ih,List.append_assoc]

theorem exact_reverse (a : Encoding α) (xs : List α) :
    (execute machine (pack a xs) []).val=pack a xs.reverse := by
  have initial : (execute init (pack a xs) []).val=state (pack a) a [] xs := by
    rw [init,invoke,EmptyMachine.fixed_ok,GraphScan.execute_scan,copy,join_ok];rfl
  let f (zs : List α) (z : α):=z::zs
  have run:=exact_fold (pack a) a f swapJoin width (fun v x=>swapped (pack a v) (a x)) [] xs
  rw [machine,thenDo,Compose.exact_result,initial,run]
  · simpa only [List.append_nil] using congrArg (pack a) (reversed xs [])
  · rintro pre rest rfl
    simp only [f,reversed,List.append_nil,state,pairWord,List.length_append,Bootstrap.record_size,pack_reverse,
      pack_append,width,P.atN]
    omega

end MostLikelyDelaunay.FoldReverse
