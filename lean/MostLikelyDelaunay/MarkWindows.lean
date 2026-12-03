-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.LayoutFrameTools

namespace MostLikelyDelaunay.MarkWindows
open LayoutCode LayoutIndex LayoutLists LayoutFrameTools

variable {α : Type} [Rep α]

abbrev Triple (α : Type) := (α × α) × α

def aux (first prev : α) : List α → List (Triple α)
  | [] => []
  | x :: xs => ((prev,x), xs.headD first) :: aux first x xs

def closed (zero : α) (xs : List α) := aux (xs.headD zero) (xs.getLastD zero) xs

private def atIndex (zero : α) (s : List α) (i : ℕ) : Triple α :=
  (((s.drop i).headD zero, (s.drop (i+1)).headD zero), (s.drop (i+2)).headD zero)

omit [Rep α] in
private theorem enumerate (zero first prev : α) (xs : List α) :
    (List.range xs.length).map (atIndex zero (prev::xs++[first]))=aux first prev xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,aux]
    congr 1
    · cases xs <;> rfl
    · exact ih x

private def one (zero : α) : Op (List α × ℕ) (Triple α) :=
  let read (d : ℕ) := ((snd.add (konst d)).pair fst).comp (nthD zero)
  ((read 0).pair (read 1)).pair (read 2)

private def padded (zero : α) : Op (List α) (List α) :=
  let first := hd zero
  let last := rev.comp (hd zero)
  let suffix := (first.pair (konst ([] : List α))).comp cons
  (last.pair ((var.pair suffix).comp app)).comp cons

def machine (zero : α) : Op (List α) (List (Triple α)) :=
  ((padded zero).pair (LayoutCode.length.comp range)).comp (one zero).mapE

theorem computed (zero : α) (xs : List α) : (machine zero).val xs = closed zero xs := by
  have ends : xs.reverse.headD zero = xs.getLastD zero := by
    cases xs with
    | nil=>rfl
    | cons a as=>
      rw [List.headD_eq_head?_getD,List.head?_reverse,List.getLast?_eq_some_getLast (by simp)]
      rfl
  change (List.range xs.length).map (atIndex zero (xs.reverse.headD zero :: xs ++ [xs.headD zero]))=_
  rw [ends,enumerate]
  rfl

end MostLikelyDelaunay.MarkWindows
