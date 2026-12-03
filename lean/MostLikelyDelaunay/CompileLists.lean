-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.CompileStructural
import MostLikelyDelaunay.FaceCostGeometry

namespace MostLikelyDelaunay.CompileLists
open FaceCost WordMachine CompileStructural
open TMRegisterScan (record)
open GraphScan (Pass scan prepend execute_scan)

def pack (a : Encoding α) : Encoding (List α) := fun xs => xs.flatMap (record ∘ a)

theorem pack_append (a : Encoding α) (x y : List α) :
    pack a (x++y)=pack a x++pack a y := by simp [pack]

def unpackPass (once : Bool) : Pass 2 where
  move q b :=
    if q=0 then
      (if b then 1 else if once then 2 else 0,none)
    else if q=1 then (0,some b)
    else (2,some b)
  finish _ := none

private theorem copySuffix (once : Bool) (v : Word) : scan (unpackPass once) 2 v = v := by
  induction v with
  | nil => rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

private theorem readRecord (once : Bool) (x tail : Word) :
    scan (unpackPass once) 0 (record x++tail) =
    x++scan (unpackPass once) (if once then 2 else 0) tail := by
  induction x with
  | nil => cases once <;> rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

theorem append_exact (x y : Word) :
    (execute (GraphScan.machine (unpackPass true)) (CompilePair.pairWord x y) []).val =
    x++y := by
  rw [execute_scan,CompilePair.pairWord,readRecord]
  exact congrArg (x++·) (copySuffix true y)

private theorem flatten_scan (a : Encoding α) (xs : List (List α)) :
    scan (unpackPass false) 0 (pack (pack a) xs)=pack a xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change scan _ 0 (record (pack a x)++pack (pack a) xs)=_
    rw [readRecord,List.flatten_cons,pack_append]
    exact congrArg (pack a x++·) ih

def append [Width α] (a : Encoding α) :
    Native (prod (pack a) (pack a)) (pack a) Code.appendC where
  machine := GraphScan.machine (unpackPass true)
  correct x := (append_exact (pack a x.1) (pack a x.2)).trans (pack_append a x.1 x.2).symm

def flatten [Width α] (a : Encoding α) :
    Native (pack (pack a)) (pack a) concatC where
  machine := GraphScan.machine (unpackPass false)
  correct x := (execute_scan _ _ _).trans (flatten_scan a x)

def cons [Width α] [Width β] {a : Encoding α} {b : Encoding β}
    {f : Code α β} {g : Code α (List β)} (nf : Native a b f) (ng : Native a (pack b) g) :
    Native a (pack b) (consC f g) where
  machine := (pair nf ng).machine
  correct x := (pair nf ng).correct x

def singleton [Width α] [Width β] {a : Encoding α} {b : Encoding β}
    {f : Code α β} (nf : Native a b f) : Native a (pack b) (Code.singletonC f) where
  machine := (cons nf (fixed a (pack b) [])).machine
  correct x := (cons nf (fixed a (pack b) [])).correct x

end MostLikelyDelaunay.CompileLists
