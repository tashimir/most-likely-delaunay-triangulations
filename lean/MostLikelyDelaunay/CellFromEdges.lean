-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCells
import MostLikelyDelaunay.GridFinal
import MostLikelyDelaunay.Canonical

namespace MostLikelyDelaunay.CellFromEdges
open WordMachine BuildCircuit LayoutCode CellRows
open SingleConstruction GridEdgeListProducer GridSparseLabels PlaneLayoutGrid
open PlaneLayoutDrawing (bars)

def drawTape := ((input.apply GridFinal.machine).pair (input.apply FromEdges.data).L).machine

theorem same_bars {raw : List Arc} (deg : Degree raw) (simplicity : Simple raw) (plan : Planar raw)
    (out : Output (encoded raw)) (run : compute (encoded raw)=some out) :
    bars (drawing out.grid)=(Canonical.template raw deg simplicity plan).D := by
  let fixed:=(compute (encoded raw)).get (Canonical.succeeds deg simplicity plan)
  have e : fixed=out := Option.some.inj ((Option.some_get _).trans run)
  change bars (drawing out.grid)=bars (drawing fixed.grid)
  rw [e]

private theorem endsWord {n : ℕ} (es : List (Fin n×Fin n)) :
    enc (es.map (fun e=>(e.1.val,e.2.val)))=ForestWalk.tape ForestFromEdges.vertex es := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    change CompilePair.pairWord (enc (e.1.val,e.2.val)) (enc (es.map (fun a=>(a.1.val,a.2.val))))=CompilePair.pairWord _ (ForestWalk.tape _ es)
    rw [ih];rfl

theorem edges_tape (es : List (Fin n×Fin n)) (out : Output es) :
    enc (edges out.grid)=ForestWalk.tape ForestFromEdges.vertex es := by
  let endpoint:=fun e:Fin n×Fin n=>(e.1.val,e.2.val)
  have eq : edges out.grid=es.map endpoint := by
    unfold edges
    rw [out.labels]
    calc
      _ = (List.ofFn es.get).map endpoint := (List.map_ofFn ..).symm
      _ = _ := by rw [List.ofFn_get]
  rw [eq]
  exact endsWord es

theorem drawing (raw : List Arc) (k : ℕ) (deg : Degree raw) (simplicity : Simple raw) (plan : Planar raw) :
    ∃ out : Output (encoded raw),compute (encoded raw)=some out ∧ RoutingInput.Cubic out.grid.g ∧
      bars (PlaneLayoutGrid.drawing out.grid)=(Canonical.template raw deg simplicity plan).D ∧
      (execute drawTape (ClassesEncoding.encode raw k) []).val=tape out.grid := by
  obtain ⟨out,done,positions⟩:=GridFinal.from_edges raw k deg simplicity plan
  refine ⟨out,done,by rw [out.labels];exact (cubic_iff _).mpr (input_degree raw deg),
    same_bars deg simplicity plan out done,?_⟩
  rw [drawTape,Wire.correct]
  simp only [val_pair,Wire.L,val_side,val_apply,val_input,positions,FromEdges.canonical_data,FromEdges.dataWord,proj,ite_true]
  change _=CompilePair.pairWord (enc (points out.grid)) (enc (edges out.grid))
  rw [coordinate_tape,edges_tape]

theorem decoded_drawing (w : Word) (hw : ClassesEncoding.Legal w) :
    let raw:=(ClassesEncoding.decode w).val.1
    ∃ out : Output (encoded raw),compute (encoded raw)=some out ∧ RoutingInput.Cubic out.grid.g ∧
      bars (PlaneLayoutGrid.drawing out.grid)=(Canonical.template raw hw.1 hw.2.1 hw.2.2).D ∧
      (execute drawTape w []).val=tape out.grid := by
  intro raw
  let es:=encoded raw
  obtain ⟨out,done,positions⟩:=GridFinal.forest_grid es (input_degree raw hw.1) (input_simple raw hw.2.1) hw.2.2
  refine ⟨out,done,by rw [out.labels];exact (cubic_iff _).mpr (input_degree raw hw.1),
    same_bars hw.1 hw.2.1 hw.2.2 out done,?_⟩
  have result : (execute GridFinal.machine w []).val=CompileLists.pack PackedBase.coord
      (List.ofFn (fun v=>(out.grid.x v,out.grid.y v))) := by
    rw [GridFinal.machine,Compose.exact_result,FromEdges.exact_data];exact positions
  rw [drawTape,Wire.correct]
  simp only [val_pair,Wire.L,val_side,val_apply,val_input,result,FromEdges.exact_data,FromEdges.dataWord,proj,ite_true]
  change _=CompilePair.pairWord (enc (points out.grid)) (enc (edges out.grid))
  rw [coordinate_tape,edges_tape]

def recordsFromEdges := Compose.machine drawTape GridCells.records.tm

theorem cells_marks_from_edges : ∃ (M : Machine) (C d : ℕ), ∀ raw k (deg : Degree raw)
    (simplicity : Simple raw) (plan : Planar raw),
    let D:=(Canonical.template raw deg simplicity plan).D
    ∃ rs : MarkCells.CellOutput,
      (execute M (ClassesEncoding.encode raw k) []).val=enc rs ∧
      (∀ t u : ℚ,rs.1.1.map (Marks.interpret t) ++ rs.1.2.map (Marks.interpret u)=CellRealization.records D t u ∧
        rs.2.map (Marks.interpret t)=List.ofFn (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow D v))) ∧
      (execute M (ClassesEncoding.encode raw k) []).val.length+
        (execute M (ClassesEncoding.encode raw k) []).cost≤C*((ClassesEncoding.encode raw k).length+1)^d := by
  obtain ⟨C,d,bound⟩:=WordMachine.cost recordsFromEdges
  refine ⟨recordsFromEdges,C,d,?_⟩
  intro raw k deg simplicity plan D
  obtain ⟨o,_,hc,he,run⟩:=drawing raw k deg simplicity plan
  refine ⟨GridCells.records.val (points o.grid,edges o.grid),?_,?_,by simpa using bound (ClassesEncoding.encode raw k) []⟩
  · rw [recordsFromEdges,Compose.exact_result,run]
    exact GridCells.records.run _
  · intro t u
    change bars (PlaneLayoutGrid.drawing o.grid)=D at he
    rw [←he]
    exact GridCells.canonical o.grid hc t u

end MostLikelyDelaunay.CellFromEdges
