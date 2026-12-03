-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Marks

namespace MostLikelyDelaunay.MarkCells
open WordMachine LayoutCode LayoutLists Marks CellRealization

abbrev ShapeInput := List (ZGrid × List ZGrid) × List ZGrid
abbrev CellOutput := (List Tagged × List Tagged) × List Tagged

def allRows : Op (List ZGrid) (List Tagged) :=
  (MarkWindows.machine (default : ZGrid)).comp (OpMap cycle)

private theorem map_aux (a b : ZGrid) (xs : List ZGrid) :
    (MarkWindows.aux a b xs).map window=CycleRecords.aux (point a) (point b) (xs.map point) := by
  induction xs generalizing b with
  | nil=>rfl
  | cons x xs ih=>
    simp only [MarkWindows.aux,List.map_cons,CycleRecords.aux,ih]
    congr 1
    cases xs <;> rfl

private theorem map_closed (xs : List ZGrid) : (MarkWindows.closed (default : ZGrid) xs).map window=
    CycleRecords.windows (xs.map point) := by
  rw [MarkWindows.closed,map_aux,CycleRecords.windows]
  congr 1
  · cases xs <;> rfl
  · induction xs using List.reverseRecOn with
    | nil=>rfl
    | append_singleton ys y _=>simp

theorem allRows_val (xs : List ZGrid) (t : ℚ) :
    (allRows.val xs).map (interpret t)=(CycleRecords.windows (xs.map point)).map (CycleRecords.cycleRecord t) := by
  change (((MarkWindows.machine _).val xs).map cycle.val).map _=_
  rw [MarkWindows.computed,←map_closed,List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  exact cycle_val x t

def records : Op ShapeInput CellOutput :=
  let allCycles := ((konst (0:ℕ)).pair fst).comp ((snd.R.comp allRows).flatE)
  let bridges := snd.comp (OpMap bridge)
  let marks := fst.comp (OpMap (fst.comp marked))
  (allCycles.pair bridges).pair marks

theorem cells_val (rows : List (ZGrid × List ZGrid)) (bs : List ZGrid) (t u : ℚ) :
    ((records.val (rows,bs)).1.1.map (interpret t) ++ (records.val (rows,bs)).1.2.map (interpret u))=
      CycleRecords.cells (rows.map (fun r=>r.2.map point)) (bs.map point) t u := by
  change ((rows.map (fun r=>allRows.val r.2)).flatten.map (interpret t) ++
    (bs.map bridge.val).map (interpret u))=_
  simp only [List.map_flatten,List.map_map,Function.comp_def,allRows_val,bridge_val,
    CycleRecords.cells,List.flatMap_def,List.map_map,Function.comp_def]

theorem marks_val (rows : List (ZGrid × List ZGrid)) (bs : List ZGrid) (t : ℚ) :
    (records.val (rows,bs)).2.map (interpret t)=rows.map (fun r=>
      CycleRecords.cycleRecord t (DictTables.windowAtStart.val (point r.1))) := by
  change (rows.map (fun r=>marked.val r.1)).map (interpret t)=_
  simp only [List.map_map,Function.comp_def,mark_val]

theorem physical :
    ∃ (M : Machine) (C d : ℕ), ∀ x : ShapeInput,
      (execute M (enc x) []).val=enc (records.val x) ∧
      (execute M (enc x) []).val.length+(execute M (enc x) []).cost ≤ C*((enc x).length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost records.tm
  exact ⟨records.tm,C,d,fun x=>⟨records.run x,by simpa using h (enc x) []⟩⟩

end MostLikelyDelaunay.MarkCells
