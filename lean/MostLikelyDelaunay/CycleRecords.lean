-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationFrames

namespace MostLikelyDelaunay.CycleRecords

open CellRealization
abbrev Window := (Grid × Grid) × Grid

def aux (first prev : Grid) : List Grid → List Window
  | [] => []
  | x::xs => ((prev,x),xs.headD first) :: aux first x xs

def windows (xs : List Grid) := aux (xs.headD (0,0)) (xs.getLastD (0,0)) xs

def direction (p q : Grid) : Dir :=
  if q.1<p.1 then .west else if p.1<q.1 then .east else if q.2<p.2 then .south else .north

theorem direction_next (p : Grid) (d : Dir) : direction p (next p d)=d := by
  cases d <;> simp [direction,next]

def cycleRecord (t : ℚ) (w : Window) :=
  cycleCell w.1.2 (direction w.1.2 w.2) (direction w.1.2 w.1.1) t

def cells (cs : List (List Grid)) (bs : List Grid) (t t' : ℚ) :=
  cs.flatMap (fun xs => (windows xs).map (cycleRecord t)) ++ bs.map (fun p => bridgeCell p t')

theorem middle_aux (first prev : Grid) (xs : List Grid) :
    (aux first prev xs).map (fun w => w.1.2)=xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp only [aux,List.map_cons,ih]

theorem middle (xs : List Grid) : (windows xs).map (fun w => w.1.2)=xs :=
  middle_aux ..

theorem positions (cs : List (List Grid)) (bs : List Grid) (t t' : ℚ) :
    (cells cs bs t t').map Cell.pos=cs.flatten++bs := by
  have cycle (xs : List Grid) : ((windows xs).map (cycleRecord t)).map Cell.pos=xs := by
    simpa only [List.map_map,Function.comp_def,cycleRecord,cycleCell] using middle xs
  induction cs with
  | nil => simp [cells,bridgeCell,List.map_map,Function.comp_def]
  | cons x xs ih =>
    change (((windows x).map (cycleRecord t) ++ xs.flatMap _) ++ _).map Cell.pos = (x++xs.flatten)++bs
    rw [List.append_assoc,List.map_append,cycle]
    simpa only [cells,List.append_assoc] using congrArg (fun l : List Grid => x ++ l) ih

end MostLikelyDelaunay.CycleRecords
