-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.SiteCells
import MostLikelyDelaunay.MarkCells

namespace MostLikelyDelaunay.SiteDrawing
open WordMachine LayoutCode LayoutLists BinaryOps SiteLocal
open SiteCells SiteFractions Marks MarkCells

abbrev Input := (Ratio × Ratio) × ShapeInput

private def attach : Op (Ratio × List Tagged) (List Data) := (var : Op Data Data).mapE
def cellData : Op Input (List Data) :=
  let table:=snd.comp records
  let first:=(fst.L.pair table.L.L).comp attach
  let second:=(fst.R.pair table.L.R).comp attach
  (first.pair second).comp app

def realization := cellData.comp allCells

theorem interpreted (t u : Ratio) (s : ShapeInput) :
    (cellData.val ((t,u),s)).map cell=
    CycleRecords.cells (s.1.map (fun r=>r.2.map point)) (s.2.map point) (ratio t) (ratio u) := by
  rw [←cells_val s.1 s.2 (ratio t) (ratio u)]
  change (((records.val s).1.1.map (fun c=>(t,c)))++((records.val s).1.2.map (fun c=>(u,c)))).map cell=_
  rw [List.map_append,List.map_map,List.map_map];rfl

theorem admissible (t u : Ratio) (s : ShapeInput) (ht:t.2.n≠0) (hu:u.2.n≠0) :
    ∀ a∈cellData.val ((t,u),s),valid a := by
  intro a h
  change a∈((records.val s).1.1.map (fun c=>(t,c)))++((records.val s).1.2.map (fun c=>(u,c))) at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨_,_,rfl⟩:=List.mem_map.mp h; exact ht
  · obtain ⟨_,_,rfl⟩:=List.mem_map.mp h; exact hu

theorem vertices (t u : Ratio) (s : ShapeInput) (ht:t.2.n≠0) (hu:u.2.n≠0) :
    ∃ ps : List (List XY), (execute realization.tm (enc ((t,u),s)) []).val=enc ps ∧
    ps.map (List.map xy)=
      (CycleRecords.cells (s.1.map (fun r=>r.2.map point)) (s.2.map point) (ratio t) (ratio u)).map CellRealization.vertices ∧
    ∀ r∈ps,∀ p∈r,good p := by
  let cs:=cellData.val ((t,u),s)
  have ok:=admissible t u s ht hu
  refine ⟨cs.map (verticesCode native).val,realization.run _,?_,?_⟩
  · rw [←interpreted,List.map_map,List.map_map]
    exact List.map_congr_left fun c hc=>(four native c (ok c hc)).1
  · intro a ha;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ha
    exact (four native c (ok c hc)).2

theorem bit_polynomial : ∃ C d : ℕ,∀ w : Word,
    (execute realization.tm w []).val.length+(execute realization.tm w []).cost≤C*(w.length+1)^d := by
  obtain ⟨C,d,h⟩:=WordMachine.cost realization.tm
  exact ⟨C,d,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.SiteDrawing
