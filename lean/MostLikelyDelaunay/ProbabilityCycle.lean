-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.GridCellContactModel
import MostLikelyDelaunay.DecisionCell
import MostLikelyDelaunay.CandidateDecoding

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility BarOutline VisibilityOutline CycleRecords CellRealization RouteGeometry
open DecisionCell CellTests

def pred (i : Fin n) : Fin n :=
  ⟨if i.val=0 then n-1 else i.val-1, by split <;> omega⟩

theorem pred_injective (n : ℕ) : Function.Injective (@pred n) := by
  intro i j e
  have z:=congrArg Fin.val e
  change (if i.val=0 then n-1 else i.val-1)=(if j.val=0 then n-1 else j.val-1) at z
  apply Fin.ext
  split at z <;> split at z <;> omega

theorem pred_ne {n : ℕ} (many : 2≤n) (i : Fin n) : pred i≠i := by
  intro eq
  have h:=congrArg Fin.val eq
  change (if i.val=0 then n-1 else i.val-1)=i.val at h
  split at h <;> omega

private theorem descend {n : ℕ} (i : Fin n) (k : ℕ) (bound : k ≤ i.val) :
    (pred^[k] i).val = i.val-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (if (pred^[k] i).val=0 then n-1 else (pred^[k] i).val-1) = _
    rw [ih (by omega)]; split <;> omega

theorem pred_cycle (n : ℕ) : CycleRepair.OneCycle (@pred n) := by
  intro i j
  have h := i.isLt
  let z : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have hz : pred^[i.val] i=z := Fin.ext (by simpa [z] using descend i i.val le_rfl)
  have hl : pred^[(i.val+1)] i=last := by rw [Function.iterate_succ_apply',hz]; rfl
  refine ⟨(n-1-j.val)+(i.val+1),?_⟩
  rw [Function.iterate_add_apply,hl]
  apply Fin.ext
  rw [descend last _ (by dsimp [last]; omega)]
  change n-1-(n-1-j.val)=j.val
  have := j.isLt
  omega

def walk (D : Bars n m) (v : Fin n) := boundary (outline D v)
def rows (D : Bars n m) (v : Fin n) := windows (walk D v)
abbrev Id (D : Bars n m) (v : Fin n) := Fin (rows D v).length
def window (D : Bars n m) {v : Fin n} (i : Id D v) : Window := (rows D v).get i
def locate (D : Bars n m) {v : Fin n} (w : Window) (mem : w∈rows D v) : Id D v :=
  ⟨(rows D v).idxOf w,List.idxOf_lt_length_of_mem mem⟩
theorem recover (D : Bars n m) {v : Fin n} (w : Window) (mem : w∈rows D v) :
    window D (locate D w mem)=w := List.getElem_idxOf _

def kind (w : Window) : DecisionCell.Shape :=
  if direction w.1.2 w.1.1=opposite (direction w.1.2 w.2) then .straight else .corner

def tipRow (E : Corridor) : Side → Window
  | .lower => (((E.x,mid E-1),tip E .lower),(E.x-1,mid E))
  | .upper => (((E.x,mid E+3),tip E .upper),(E.x+1,mid E+2))

def designatedRow (D : Bars n m) (v : Fin n) : Window :=
  let b:=outline D v
  (((b.left+1,b.level+10),(b.left,b.level+10)),(b.left-1,b.level+10))

theorem tip_mem (D : Bars n m) (H : GridCellContactModel.Contacts D) (e : Fin m) (s : Side) :
    tipRow (corridor D e) s ∈ rows D (OrthogonalOrder.atVertex D e s) := by
  have tri:=H.turns e s
  cases s <;> exact interior_window tri

theorem designated_mem (D : Bars n m) (H : GridCellContactModel.Contacts D) (v : Fin n) :
    designatedRow D v∈rows D v := interior_window (H.designated v).1

def onEdge (D : Bars n m) (H : GridCellContactModel.Contacts D) (e : Fin m) (s : Side) :
    Sigma (Id D) := ⟨OrthogonalOrder.atVertex D e s,locate D _ (tip_mem D H e s)⟩

def marked (D : Bars n m) (H : GridCellContactModel.Contacts D) (v : Fin n) : Id D v :=
  locate D _ (designated_mem D H v)

theorem tip_kind (E : Corridor) (s : Side) : kind (tipRow E s)=.corner := by
  cases s <;> simp [kind,tipRow,tip,direction,opposite,turn]

theorem designated_kind (D : Bars n m) (v : Fin n) : kind (designatedRow D v)=.straight := by
  simp [kind,designatedRow,direction,opposite,turn]

theorem row_count (D : Bars n m) (H : GridCellContactModel.Contacts D) (v : Fin n) :
    3≤(rows D v).length := by
  have L:=congrArg List.length (middle (walk D v))
  obtain ⟨a,b,h⟩:=(H.designated v).1
  change (walk D v) = _ at h
  simp only [List.length_map] at L
  rw [rows,L,h,List.length_append]; simp; omega

end MostLikelyDelaunay.Probability
