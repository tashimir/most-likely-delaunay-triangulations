-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CutMap
import MostLikelyDelaunay.ForestEquality
import MostLikelyDelaunay.Catalogue

namespace MostLikelyDelaunay.CutLookup
open WordMachine CompilePair CompileStructural CompileLists
open Fold (thenDo side halves)
open EmptyMachine (fixed fixed_ok)
open CompileFirst (binary run_binary)

def keyTest := binary (side true) (thenDo (side false) (side true)) ForestEquality.machine
def selectValue := CompileSelect.choose keyTest
  (binary (thenDo (side false) (side false)) (fixed []) join) (fixed [])

def matchKey [DecidableEq α] (k : α) (row : α×β) := if k=row.1 then some row.2 else none

theorem one [DecidableEq α] (a : Encoding α) (inj : Function.Injective a) (b : Encoding β)
    (k : α) (row : α×β) :
    (execute selectValue (pairWord (a k) (prod a b row)) []).val=pack b (matchKey k row).toList := by
  let x:=pairWord (a k) (prod a b row)
  have test : (execute keyTest x []).val=CompileUnary.flag (decide (k=row.1)) := by
    simp only [x,keyTest,run_binary,thenDo,Compose.exact_result,prod,halves,ite_true,
      Bool.false_eq_true,ite_false,ForestEquality.exact_eq,inj.eq_iff]
  change (execute selectValue x []).val=_
  rw [selectValue,CompileSelect.selected _ _ _ _ _ test]
  by_cases h:k=row.1
  · simp only [h,decide_true,ite_true,run_binary,thenDo,Compose.exact_result,x,prod,halves,
      Bool.false_eq_true,ite_false,join_ok,fixed_ok,matchKey]
    rfl
  · simp [h,matchKey,fixed_ok,pack]

def emptyTest := Catalogue.machine (.node [true] (.leaf [false]) (.leaf [false]))
theorem empty_ok (w : Word) : (execute emptyTest w []).val=CompileUnary.flag (decide (w=[])) := by
  rw [emptyTest,Catalogue.exact_table]
  cases w with
  | nil=>rfl
  | cons b w=>cases b <;> rfl

def firstOr (d : Word) := CompileSelect.choose emptyTest (fixed d) (side true)

theorem first_ok (b : Encoding β) (d : Word) (xs : List β) :
    (execute (firstOr d) (pack b xs) []).val=(xs.head?.map b).getD d := by
  rw [firstOr,CompileSelect.selected _ _ _ _ _ (empty_ok _)]
  cases xs with
  | nil=>exact fixed_ok ..
  | cons x xs=>
    have ne : pack b (x::xs)≠[] := by
      intro h
      have k:=congrArg List.length h
      change (TMRegisterScan.record (b x) ++pack b xs).length=0 at k
      rw [List.length_append,Bootstrap.record_size] at k
      omega
    simp only [ne,decide_false,Bool.false_eq_true,ite_false]
    exact halves true (b x) (pack b xs)

def machine (default : Word) := thenDo (CutMap.machine selectValue) (firstOr default)

private theorem lookup_head [DecidableEq α] (k : α) (rows : List (α×β)) :
    (rows.filterMap (matchKey k)).head? = rows.lookup k := by
  induction rows with
  | nil=>rfl
  | cons q qs ih=>
    cases q with
    | mk x y=>
      by_cases h:k=x
      · subst x;simp [matchKey]
      · have ne : (k==x)=false := beq_eq_false_iff_ne.mpr h
        simp [List.lookup_cons,matchKey,h,ne,ih]

theorem exact_word [DecidableEq α] (a : Encoding α) (inj : Function.Injective a) (b : Encoding β)
    (k : α) (rows : List (α×β)) (default : Word) :
    (execute (machine default) (pairWord (a k) (pack (prod a b) rows)) []).val=
      ((rows.lookup k).map b).getD default := by
  rw [machine,thenDo,Compose.exact_result,CutMap.exact_filterMap a (prod a b) b matchKey
    selectValue (one a inj b),first_ok,lookup_head]

theorem exact_some [DecidableEq α] (a : Encoding α) (inj : Function.Injective a) (b : Encoding β)
    (k : α) (rows : List (α×β)) (v : β) (h : rows.lookup k=some v) (default : Word) :
    (execute (machine default) (pairWord (a k) (pack (prod a b) rows)) []).val=b v := by
  simp only [exact_word a inj b,h,Option.map_some,Option.getD_some]

theorem exact_lookup [DecidableEq α] (a : Encoding α) (inj : Function.Injective a) (b : Encoding β)
    (k : α) (rows : List (α×β)) (d : β) :
    (execute (machine (b d)) (pairWord (a k) (pack (prod a b) rows)) []).val=b ((rows.lookup k).getD d) := by
  rw [exact_word a inj b]
  cases rows.lookup k <;> rfl

end MostLikelyDelaunay.CutLookup
