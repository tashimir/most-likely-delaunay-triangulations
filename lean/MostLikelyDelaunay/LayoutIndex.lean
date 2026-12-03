-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.LayoutCode
import MostLikelyDelaunay.FrontRank

namespace MostLikelyDelaunay.LayoutIndex
open LayoutCode WordMachine CompileLists CompilePair CompileUnary
open Fold (thenDo side call invoke)
open GraphScan (Pass scan)
variable {α : Type} [Rep α]

private def strip : Pass 1 where
  move q _:=if q=0 then (1,none) else (1,some true)
  finish _:=none

private theorem shifted (w : Word) : scan strip 1 w=tally w.length := by
  induction w with
  | nil=>rfl
  | cons x xs ih=>exact congrArg (true::·) ih

private theorem ranked [DecidableEq α] (inject : Function.Injective (@enc α _)) (v : α) (xs : List α) :
    (xs.map enc).idxOf (enc v)=xs.idxOf v := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h:x=v
    · subst x;simp
    · have diff : enc x≠enc v:=fun eq=>h (inject eq)
      simp [diff,h,ih]

def idx [DecidableEq α] (inject : Function.Injective (@enc α _)) : Op (α×List α) ℕ where
  val x:=x.2.idxOf x.1
  tm:=thenDo (call (side true) (side false) FrontRank.machine) (GraphScan.machine strip)
  run x:=by
    obtain ⟨v,xs⟩:=x
    rw [thenDo,Compose.exact_result,invoke]
    change (execute _ (execute _ (execute (side true) (pairWord (enc v) (pack enc xs)) []).val _).val []).val=_
    rw [Fold.halves]
    change (execute _ (execute _ (enc v) (execute (side false) (pairWord (enc v) (pack enc xs)) []).val).val []).val=_
    rw [Fold.halves]
    have bank : pack enc xs=TMRegisterScan.bank (xs.map enc) := by simp [pack,TMRegisterScan.bank,List.flatMap_map,Function.comp_def]
    change (execute _ (execute _ (enc v) (pack enc xs)).val []).val=_
    rw [bank,FrontRank.execute_rank,ranked inject v xs,GraphScan.execute_scan]
    generalize xs.idxOf v=i
    generalize (xs.map enc).contains (enc v)=b
    cases i with
    | zero=>rfl
    | succ i=>
      change scan strip 1 (List.replicate i true++[b])=tally (i+1)
      rw [shifted];simp

private def tail := side false
private theorem tail_ok (xs : List α) : (execute tail (pack enc xs) []).val=pack enc xs.tail := by
  cases xs with
  | nil=>exact GraphScan.execute_scan _ [] []
  | cons x xs=>exact Fold.halves false ..

private theorem small (i : ℕ) (xs : List α) : (pack enc (xs.drop i)).length≤(pack enc xs).length := by
  have h:=congrArg List.length (pack_append enc (xs.take i) (xs.drop i))
  rw [List.take_append_drop,List.length_append] at h
  omega

def drop : Op (ℕ×List α) (List α) where
  val x:=x.2.drop x.1
  tm:=call (side false) (side true) (Iterate.machine tail .var)
  run x:=by
    obtain ⟨i,xs⟩:=x
    rw [invoke]
    change (execute _ (execute (side false) (pairWord (tally i) (pack enc xs)) []).val
      (execute (side true) (pairWord (tally i) (pack enc xs)) []).val).val=_
    rw [Fold.halves,Fold.halves]
    have h:=Iterate.trace tail .var (pack enc xs) (tally i) (fun j=>pack enc (xs.drop j))
      (by simp) (fun j _=>by rw [tail_ok,List.tail_drop]) (fun j _=>by
        change _≤(pack enc xs).length+_;have u:=small j xs;omega)
    change (execute _ (pack enc xs) (tally i)).val=pack enc (xs.drop i)
    rw [show (tally i).length=i from List.length_replicate] at h
    exact h

def hd (d : α) : Op (List α) α where
  val xs:=xs.headD d
  tm:=CutLookup.firstOr (enc d)
  run xs:=by rw [show (execute _ (enc xs) []).val=_ from CutLookup.first_ok enc (enc d) xs]
             cases xs <;> rfl

end MostLikelyDelaunay.LayoutIndex
