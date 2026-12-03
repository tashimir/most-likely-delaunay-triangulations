-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.LayoutIndex
import MostLikelyDelaunay.FrontDictionary
import MostLikelyDelaunay.Digits

namespace MostLikelyDelaunay.LayoutLists
open LayoutCode LayoutIndex WordMachine CompileLists CompilePair CompileUnary
open Fold (call invoke side)
variable {α β : Type} [Rep α] [Rep β]

def app : Op (List α×List α) (List α) where
  val x:=x.1++x.2
  tm:=GraphScan.machine (unpackPass true)
  run x:=(append_exact _ _).trans (pack_append enc x.1 x.2).symm

def OpMap (p : Op α β) : Op (List α) (List β) :=
  ((konst (0:ℕ)).pair var).comp ((snd.comp p).mapE)

def dedup [DecidableEq α] (inj : Function.Injective (@enc α _)) : Op (List α) (List α) where
  val:=List.dedup
  tm:=FrontDictionary.machine
  run xs:=by
    have bank (l : List α) : enc l=TMRegisterScan.bank (l.map enc) := by
      change pack enc l=_
      simp [pack,TMRegisterScan.bank,List.flatMap_map,Function.comp_def]
    rw [bank,FrontDictionary.execute_dictionary,bank]
    congr 1
    induction xs with
    | nil=>rfl
    | cons x xs ih=>
      by_cases h:x∈xs
      · have hit : enc x ∈ xs.map enc:=List.mem_map_of_mem h
        simp [List.dedup_cons_of_mem h,List.dedup_cons_of_mem hit,ih]
      · have no : enc x ∉ xs.map enc:=by
          rintro mem;obtain ⟨_,hy,eq⟩:=List.mem_map.mp mem;exact h (inj eq ▸ hy)
        simp [List.dedup_cons_of_notMem h,List.dedup_cons_of_notMem no,ih]

def le : Op (ℕ×ℕ) Bool := ⟨fun p=>decide (p.1≤p.2),call (side true) (side false) compareMachine,
  fun ⟨a,b⟩=>by rw [invoke];exact (by
    change (execute _ (execute (side true) (pairWord (tally a) (tally b)) []).val
      (execute (side false) (pairWord (tally a) (tally b)) []).val).val=_
    rw [Fold.halves,Fold.halves];exact compare_exact a b)⟩

def sub : Op (ℕ×ℕ) ℕ := ⟨fun p=>p.1-p.2,call (side true) (side false) Digits.subM,
  fun ⟨a,b⟩=>by rw [invoke];exact (by
    change (execute _ (execute (side true) (pairWord (tally a) (tally b)) []).val
      (execute (side false) (pairWord (tally a) (tally b)) []).val).val=_
    rw [Fold.halves,Fold.halves];exact Digits.sub_ok a b)⟩

def choose (b : Op α Bool) (x y : Op α β) : Op α β where
  val a:=if b.val a then x.val a else y.val a
  tm:=CompileSelect.choose b.tm x.tm y.tm
  run a:=by rw [CompileSelect.selected _ _ _ _ _ (b.run a),x.run,y.run];cases b.val a <;> rfl

def lesser : Op (ℕ×ℕ) ℕ :=
  ⟨fun p=>min p.1 p.2,(choose le fst snd).tm,fun ⟨a,b⟩=>by
    rw [(choose le fst snd).run];by_cases h:a≤b <;> simp [choose,le,fst,snd,h,Nat.min_def]⟩

private def least2 := ForestWalkCore.feed join lesser.tm

private theorem least_step (i j : ℕ) : (execute least2 (tally i) (tally j)).val=tally (min i j) := by
  rw [least2,ForestWalkCore.fed,join_ok];exact lesser.run (i,j)

private theorem decreasing (xs : List ℕ) (a : ℕ) : xs.foldl min a ≤ a := by
  induction xs generalizing a with
  | nil=>rfl
  | cons x xs ih=>exact (ih (min a x)).trans (Nat.min_le_left ..)

def leastFold : Op (ℕ×List ℕ) ℕ where
  val x:=x.2.foldl min x.1
  tm:=Fold.machine least2 .var
  run x:=by
    obtain ⟨a,xs⟩:=x
    apply Fold.exact_fold tally tally min least2 .var least_step a xs
    intro pre rest eq
    have h:=decreasing pre a
    rw [eq]
    simp only [Fold.state,pairWord,List.length_append,Bootstrap.record_size,pack_append,
      tally,List.length_replicate,FaceCost.P.atN]
    omega

def tail : Op (List α) (List α) where
  val:=List.tail
  tm:=side false
  run xs:=by
    cases xs with
    | nil=>exact GraphScan.execute_scan _ [] []
    | cons x xs=>exact Fold.halves false ..

def mind : Op (ℕ×List ℕ) ℕ :=
  Op.test injectNat (snd.comp LayoutCode.length) (konst 0) fst
    (((snd.comp (hd 0)).pair (snd.comp tail)).comp leastFold)

theorem mind_eq (k : ℕ) (ns : List ℕ) : mind.val (k,ns)=ns.min?.getD k := by cases ns <;> rfl

def nthD (a : α) : Op (ℕ×List α) α := drop.comp (hd a)

end MostLikelyDelaunay.LayoutLists
