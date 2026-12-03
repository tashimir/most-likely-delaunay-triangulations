-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.CellRows
import MostLikelyDelaunay.CellSort
import MostLikelyDelaunay.PlaneLayoutColumnCost

namespace MostLikelyDelaunay.CellColumns
open LayoutCode LayoutLists LayoutIndex
open LayoutFrameTools CellRows BinaryOps
open PlaneLayoutGrid PlaneLayoutDrawing PlaneLayoutSegments

def tag [Rep α] (d : α) : Op (List α) (List (ℕ×α)) :=
  let atOne:=(snd.pair fst).comp (CellRows.get d)
  (var.pair (length.comp range)).comp ((snd.pair atOne).mapE)

theorem tag_values [Rep α] (d : α) (f : Fin n→α) :
    (tag d).val (List.ofFn f)=List.ofFn fun i=>(i.val,f i) := by
  change (List.range (List.ofFn f).length).map (fun i=>(i,(CellRows.get d).val (i,List.ofFn f)))=_
  apply List.ext_getElem
  · simp
  · intro i h _
    have hi:i<n:=by simpa using h
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact congrArg (Prod.mk i) (atIndex f ⟨i,hi⟩ d)

abbrev Entry := ℕ×Oriented
def item (P : GridInput n m) (i : Fin m) : Entry := (i.val,oriented P i)

def compareBy (cmp : Op (Track×Track) Bool) : Op (Entry×Entry) Bool :=
  (fst.R.R.pair snd.R.R).comp cmp

def zero : Pos := (⟨0⟩,⟨0⟩)
def zeroEdge : Oriented := ((0,0),(zero,zero))
def priority : Op (Track×Track) Bool := (fst.R.L.pair snd.R.L).comp leOp

def orderList (cmp : Op (Track×Track) Bool) : Op (List Oriented) (List ℕ) :=
  ((((tag zeroEdge).comp (CellSort.sort (compareBy priority))).comp
    (CellSort.sort (compareBy cmp))).comp (OpMap fst))

def order (P : GridInput n m) :=
  PlaneLayoutOrder.layout (tracks (drawing P)).high (before (tracks (drawing P))) (List.finRange m)

theorem order_exact (cmp : Op (Track×Track) Bool) (P : GridInput n m)
    (cmp_ok : ∀ a b, cmp.val ((oriented P a).2,(oriented P b).2)=before (tracks (drawing P)) a b) :
    (orderList cmp).val (List.ofFn (oriented P))=(order P).map Fin.val := by
  change ((PlaneLayoutOrder.columns (fun a b=>(compareBy cmp).val (a,b))
    (PlaneLayoutOrder.columns (fun a b=>(compareBy priority).val (a,b))
    ((tag zeroEdge).val (List.ofFn (oriented P))))).map Prod.fst)=_
  rw [tag_values]
  have tab : (List.ofFn fun i=>(i.val,oriented P i))=(List.finRange m).map (item P) := List.ofFn_eq_map
  rw [tab]
  have htop (a b : Fin m) : (compareBy priority).val (item P a,item P b)=
      decide ((tracks (drawing P)).high a≤(tracks (drawing P)).high b) := rfl
  have sides (a b : Fin m) : (compareBy cmp).val (item P a,item P b)=before (tracks (drawing P)) a b :=
    cmp_ok a b
  rw [PlaneLayoutColumnCost.map_columns _ _ _ htop, PlaneLayoutColumnCost.map_columns _ _ _ sides,List.map_map]
  rfl

private theorem position (v : Fin n) (xs : List (Fin n)) :
    (xs.map Fin.val).idxOf v.val=xs.idxOf v := by
  induction xs with
  | nil=>rfl
  | cons a l ih=>
    by_cases h:v=a
    · subst a;simp
    · have ne:a.val≠v.val:=fun e=>h (Fin.ext e.symm)
      simp [ne,Ne.symm h,ih]

def indices (cmp : Op (Track×Track) Bool) : Op (List Oriented) (List ℕ) :=
  ((orderList cmp).pair (length.comp range)).comp (((snd.pair fst).comp (idx injectNat)).mapE)

theorem indices_exact (cmp : Op (Track×Track) Bool) (P : GridInput n m)
    (h : ∀ a b, cmp.val ((oriented P a).2,(oriented P b).2)=before (tracks (drawing P)) a b) :
    (indices cmp).val (List.ofFn (oriented P))=List.ofFn (index (drawing P)) := by
  change (List.range (List.ofFn (oriented P)).length).map
    (fun i=>((orderList cmp).val (List.ofFn (oriented P))).idxOf i)=_
  rw [order_exact cmp P h,List.length_ofFn]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have lt:i<m:=by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact position ⟨i,lt⟩ _

end MostLikelyDelaunay.CellColumns
