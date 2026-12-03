-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.CellColumns
import MostLikelyDelaunay.RationalMachine

namespace MostLikelyDelaunay.LineMachine
open WordMachine LayoutCode LayoutLists LayoutFrameTools
open CellColumns CellRows

abbrev Entry := ℕ × ℚ

def compareMeans : Op (Entry × Entry) Bool := RationalMachine.leQ fst.R snd.R

theorem compare_val (a b : Entry) : compareMeans.val (a,b)=decide (a.2≤b.2) := rfl

def order : Op (List ℚ) (List ℕ) :=
  ((tag (0:ℚ)).comp (CellSort.sort compareMeans)).comp (OpMap fst)

def insertionLabels {n : ℕ} (d : Fin n → ℚ) : List (Fin n) :=
  PlaneLayoutOrder.columns (fun i j=>decide (d i≤d j)) (List.finRange n)

theorem order_val {n : ℕ} (d : Fin n → ℚ) :
    order.val (List.ofFn d)=(insertionLabels d).map Fin.val := by
  change (PlaneLayoutOrder.columns (fun a b=>compareMeans.val (a,b))
    ((tag (0:ℚ)).val (List.ofFn d))).map Prod.fst=_
  rw [tag_values]
  have tab : (List.ofFn fun i=>(i.val,d i))=(List.finRange n).map (fun i=>(i.val,d i)) :=
    List.ofFn_eq_map
  rw [tab,PlaneLayoutColumnCost.map_columns _ (fun i j=>decide (d i≤d j)) _ (fun _ _=>rfl),
    List.map_map]
  rfl

private def pairAt : Op (List ℕ × ℕ) (ℕ × ℕ) :=
  ((snd.pair fst).comp (get 0)).pair ((snd.pair (fst.comp tail)).comp (get 0))

def consecutive : Op (List ℕ) (List (ℕ × ℕ)) :=
  (var.pair ((tail.comp length).comp range)).comp pairAt.mapE

private theorem head_drop (xs : List ℕ) (i : ℕ) (h : i<xs.length) :
    (xs.drop i).headD 0=xs[i] := by
  rw [List.drop_eq_getElem_cons h,List.headD_cons]

theorem consecutive_val (xs : List ℕ) : consecutive.val xs=xs.zip xs.tail := by
  change (List.range xs.tail.length).map
    (fun i=>((xs.drop i).headD 0,(xs.tail.drop i).headD 0))=_
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_zip,List.length_tail]
    omega
  · intro i h₁ h₂
    have small : i<xs.tail.length := by simpa using h₁
    have big : i<xs.length := by rw [List.length_tail] at small; omega
    simp only [List.getElem_map,List.getElem_range,List.getElem_zip]
    rw [head_drop _ _ big,head_drop _ _ small]

def path : Op (List ℚ) (List (ℕ × ℕ)) := order.comp consecutive

theorem path_val {n : ℕ} (d : Fin n → ℚ) :
    path.val (List.ofFn d)=((insertionLabels d).map Fin.val).zip ((insertionLabels d).map Fin.val).tail := by
  change consecutive.val (order.val (List.ofFn d))=_
  rw [order_val,consecutive_val]

end MostLikelyDelaunay.LineMachine
