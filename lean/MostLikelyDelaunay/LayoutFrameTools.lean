-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.LayoutLists

namespace MostLikelyDelaunay.LayoutFrameTools
open LayoutCode LayoutIndex LayoutLists WordMachine
open CompileLists CompileUnary

def range : Op ℕ (List ℕ) where
  val:=List.range
  tm:=RootRange.machine
  run n:=by
    have same:(List.finRange n).map Fin.val=List.range n:=by apply List.ext_getElem <;> simp
    change (execute _ (tally n) []).val=pack tally (List.range n)
    rw [RootRange.exact_range,←same]
    unfold pack
    rw [List.flatMap_map]
    rfl

variable {α : Type} [Rep α]

def takeOp : Op (ℕ×List α) (List α) :=
  let len:=snd.comp LayoutCode.length
  ((((len.pair fst).comp sub).pair (snd.comp rev)).comp drop).comp rev

theorem take_value (i : ℕ) (xs : List α) : takeOp.val (i,xs)=xs.take i := by
  change (xs.reverse.drop (xs.length-i)).reverse=xs.take i
  rw [List.drop_reverse,List.reverse_reverse]
  by_cases h:i≤xs.length
  · rw [show xs.length-(xs.length-i)=i by omega]
  · rw [show xs.length-i=0 by omega,Nat.sub_zero,List.take_length,List.take_of_length_le (by omega)]

def eraseOp : Op (ℕ×List ℕ) (List ℕ) :=
  let pos:=idx injectNat
  let prePart:=(pos.pair snd).comp takeOp
  let rest:=((pos.add (konst 1)).pair snd).comp drop
  (prePart.pair rest).comp app

theorem erase_value (v : ℕ) (xs : List ℕ) : eraseOp.val (v,xs)=xs.erase v := by
  change (takeOp.val (xs.idxOf v,xs)) ++ xs.drop (xs.idxOf v+1) = _
  rw [take_value]
  induction xs with
  | nil=>rfl
  | cons a l ih=>
    by_cases h:a=v
    · subst a;simp
    · simp [h,ih]

def member : Op (ℕ×List ℕ) Bool :=
  (((idx injectNat).add (konst 1)).pair (snd.comp LayoutCode.length)).comp le

theorem member_value (v : ℕ) (xs : List ℕ) : member.val (v,xs)=decide (v∈xs) := by
  change decide (xs.idxOf v+1≤xs.length)=_
  simp only [Nat.succ_le_iff,List.idxOf_lt_length_iff]

def filterActive : Op (List ℕ×List ℕ) (List ℕ) :=
  (choose ((snd.pair fst).comp member) ((snd.pair (konst [])).comp cons) (konst [])).flatE

theorem filter_value (active xs : List ℕ) :
    filterActive.val (active,xs)=xs.filter (fun w=>decide (w∈active)) := by
  change xs.flatMap (fun x=>if member.val (x,active) then [x] else [])=_
  simp only [member_value,decide_eq_true_eq]
  induction xs with
  | nil=>rfl
  | cons x xs ih=>by_cases h:x∈active <;> simp [List.flatMap_cons,h,ih]

def headOpt : Op (List α) (List α) :=
  ((konst 1).pair var).comp takeOp

theorem headOpt_value (xs : List α) : headOpt.val xs=xs.head?.toList := by
  change takeOp.val (1,xs)=_
  rw [take_value]; cases xs <;> rfl

end MostLikelyDelaunay.LayoutFrameTools
