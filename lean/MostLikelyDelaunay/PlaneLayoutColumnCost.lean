-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutDrawing
import MostLikelyDelaunay.PlaneLayoutSortingCost

namespace MostLikelyDelaunay.PlaneLayoutColumnCost

open FaceCost FaceCost.Code PlaneLayoutSegments PlaneLayoutDrawing PlaneLayoutSortingCost

abbrev Row := ℚ × ((ℚ × ℚ) × (ℚ × ℚ))
def row (P : Drawing n m) (e : Fin m) : Row :=
  (e.val,((P.row (P.lo e),P.coord (P.lo e)),(P.row (P.hi e),P.coord (P.hi e))))

def low [Width A] (z : Code A Row) := left (left (right z))
def high [Width A] (z : Code A Row) := left (right (right z))

def gradient [Width A] (z : Code A Row) :=
  divQ (sub (right (right (right z))) (right (left (right z)))) (sub (high z) (low z))
def atHeight [Width A] (z : Code A Row) (y : Code A ℚ) :=
  add (right (left (right z))) (mul (sub y (low z)) (gradient z))
def direction [Width A] (z : Code A Row) (y : Code A ℚ) :=
  ifC (eqQ y (high z)) (sub (constC 0) (gradient z)) (gradient z)

def topCompare : Code (Row × Row) Bool := leQ (high fstC) (high sndC)
def compareR : Code (Row × Row) Bool :=
  let y := minQ (high fstC) (high sndC)
  let a := atHeight fstC y
  let b := atHeight sndC y
  boolAnd (leQ (low fstC) y) (boolAnd (leQ (low sndC) y)
    (ifC (ltQ a b) (constC true) (boolAnd (eqQ a b) (ltQ (direction fstC y) (direction sndC y)))))

theorem rational_compare (P : Drawing n m) (a b : Fin m) :
    compareR.val (row P a,row P b)=before (tracks P) a b := by
  let y := min ((tracks P).high a) ((tracks P).high b)
  have cast : min ((P.row (P.hi a)):ℚ) ((P.row (P.hi b)):ℚ)=(y:ℚ) := by
    dsimp [y,tracks]; exact_mod_cast (rfl : min (P.row (P.hi a)) (P.row (P.hi b))=_)
  have at' (e : Fin m) : P.coord (P.lo e) + ((y:ℚ)-P.row (P.lo e))*slope P e=x (tracks P) e y := by
    dsimp [tracks,x]; ring
  let u := min (P.row (P.hi a):ℚ) (P.row (P.hi b):ℚ)
  let z (e : Fin m) (q : ℚ) := P.coord (P.lo e)+(q-P.row (P.lo e))*slope P e
  let d (e : Fin m) (q : ℚ) := if decide (q=P.row (P.hi e)) then 0-slope P e else slope P e
  change (decide ((P.row (P.lo a):ℚ)≤u) && (decide ((P.row (P.lo b):ℚ)≤u) &&
    (if decide (z a u<z b u) then true else decide (z a u=z b u) && decide (d a u<d b u))))=
    decide (P.row (P.lo a)≤y ∧ P.row (P.lo b)≤y ∧ leftAt (tracks P) a b y)
  change u=(y:ℚ) at cast
  have z' (e : Fin m) : z e (y:ℚ)=x (tracks P) e y := at' e
  have d' (e : Fin m) : d e y=side (tracks P) e y := by
    by_cases h : y=P.row (P.hi e) <;> simp [d,side,tracks,h]
  rw [cast,z' a,z' b,d' a,d' b]
  by_cases h : x (tracks P) a y<x (tracks P) b y <;> simp [leftAt,h]

private theorem map_insert (f : A → B) (p : A → A → Bool) (q : B → B → Bool)
    (same : ∀ a b, q (f a) (f b)=p a b) (a : A) (xs : List A) :
    PlaneLayoutOrder.insert q (f a) (xs.map f)=(PlaneLayoutOrder.insert p a xs).map f := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,PlaneLayoutOrder.insert,same]; split <;> simp_all only [List.map_cons]

theorem map_columns (f : A → B) (p : A → A → Bool) (q : B → B → Bool)
    (same : ∀ a b, q (f a) (f b)=p a b) (xs : List A) :
    PlaneLayoutOrder.columns q (xs.map f)=(PlaneLayoutOrder.columns p xs).map f := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,PlaneLayoutOrder.columns,ih,map_insert f p q same]

def columnCode : Code (List Row) (List Row) := compose (sortCode compareR) (sortCode topCompare)

theorem column_exact (P : Drawing n m) :
    columnCode.val ((List.finRange m).map (row P)) =
      (PlaneLayoutOrder.layout (tracks P).high (before (tracks P)) (List.finRange m)).map (row P) := by
  have priority (a b : Fin m) :
      topCompare.val (row P a,row P b)=decide ((tracks P).high a≤(tracks P).high b) := by
    change decide ((P.row (P.hi a):ℚ)≤P.row (P.hi b)) = _; by_cases h : P.row (P.hi a)≤P.row (P.hi b) <;> simp [tracks,h]
  change (sortRun compareR (sortRun topCompare _).val).val=_
  rw [sort_value,sort_value,map_columns _ _ _ priority,map_columns _ _ _ (rational_compare P)]
  rfl

theorem column_polynomial : ∃ C k : ℕ, ∀ xs : List Row,
    width (columnCode.val xs)+columnCode.cost xs≤C*(width xs+1)^k := by
  obtain ⟨c,k,b⟩ := columnCode.cap.power
  exact ⟨c,k,fun xs => (columnCode.valid xs).trans (b _)⟩

end MostLikelyDelaunay.PlaneLayoutColumnCost
