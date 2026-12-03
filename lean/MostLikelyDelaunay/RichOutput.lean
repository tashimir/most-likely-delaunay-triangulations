-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PlacedValidity
import MostLikelyDelaunay.GridTheorem

namespace MostLikelyDelaunay.RichOutput
open LayoutCode WordMachine SingleSchedule GridAssembly SiteFractions
open PlaneLayoutGrid MeasureTheory
open PlaneLayoutDrawing (bars)
open CellRows (points edges Data)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
attribute [local irreducible] GridCells.records PlacedCells.groups SiteBudget.pairOf
  GridAssembly.bulk CellFromEdges.drawTape

abbrev Rich := Output × List PlacedCells.Group
def rich (F : Constants) : Op Data Rich :=
  let blocks:=((SiteBudget.pairOf F).R.pair GridCells.records).comp PlacedCells.groups
  (program F).pair blocks

def describes (F : Constants) (g : GraphShape.Graph) (out : Rich) := agrees F g out.1 ∧
  out.2.map (List.map (List.map xy))=PlacedCells.expected (GraphShape.template g) (bound F g.raw) ∧
  ∀ b∈out.2,PlacedValidity.ValidGroup b

theorem exact (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : Valid F ν μ) (g : GraphShape.Graph) (P : Grid g)
    (cubic : RoutingInput.Cubic P.g) (chart : bars (drawing P)=(GraphShape.template g).D) :
    describes F g ((rich F).val (points P,edges P)) := by
  let s:=GridCells.records.val (points P,edges P)
  have a:=GridAssembly.value F ν μ V g P cubic chart
  have count:g.raw.length=(GridSparseLabels.encoded g.raw).length:=by simp [GridSparseLabels.encoded]
  have budget:=SiteBudget.exact F P g.raw rfl count V.exponent_pos V.c_pos
  refine ⟨a,?_,fun _ hb=>PlacedValidity.groups _ _ hb⟩
  change (PlacedCells.groups.val (((SiteBudget.pairOf F).val (points P,edges P)).2,s)).map _=_
  rw [budget]
  exact PlacedCells.canonical (GraphShape.template g) s (bound F g.raw) a.1.1

attribute [local irreducible] rich

theorem produces (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : Valid F ν μ) :
    ∃ (R : TMCall.Routine) (C k : ℕ),∀ (g : GraphShape.Graph) (P : Grid g),
      RoutingInput.Cubic P.g → bars (drawing P)=(GraphShape.template g).D →
      let w:=CellRows.tape P
      ∃ out : Rich,describes F g out ∧ GridTheorem.Halted R w (C*(w.length+1)^k) (enc out) := by
  let m:=(rich F).tm
  obtain ⟨C,k,time⟩:=CellHalting.polynomial_steps m
  refine ⟨CellHalting.routine m,C,k,?_⟩
  intro g P h e w
  let out:=(rich F).val (points P,edges P)
  refine ⟨out,exact F ν μ V g P h e,?_⟩
  obtain ⟨n,z,le,path,halt,out⟩:=time w []
  exact ⟨n,z,by simpa using le,path,halt,out.trans ((rich F).run _)⟩

def fromEdgeWord (F : Constants) :=Compose.machine CellFromEdges.drawTape (rich F).tm

theorem from_graph (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : Valid F ν μ) :
    ∃ (R : TMCall.Routine) (C k : ℕ),∀ (w : Word) (hw : ClassesEncoding.Legal w),
      let g : GraphShape.Graph:=⟨(ClassesEncoding.decode w).val.1,hw.1,hw.2.1,hw.2.2⟩
      ∃ out : Rich,describes F g out ∧ GridTheorem.Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨C,k,time⟩:=CellHalting.polynomial_steps (fromEdgeWord F)
  refine ⟨CellHalting.routine (fromEdgeWord F),C,k,?_⟩
  intro w hw g
  obtain ⟨o,_,h,e,run⟩:=CellFromEdges.decoded_drawing w hw
  let out:=(rich F).val (points o.grid,edges o.grid)
  refine ⟨out,exact F ν μ V g o.grid h e,?_⟩
  obtain ⟨n,z,le,path,halt,ans⟩:=time w []
  have written : (execute (fromEdgeWord F) w []).val=enc out := by
    unfold fromEdgeWord
    rw [Compose.exact_result,run]
    exact (rich F).run (points o.grid,edges o.grid)
  exact ⟨n,z,by simpa using le,path,halt,ans.trans written⟩

theorem four_returned (F : Constants) (g : GraphShape.Graph) {out : Rich} (ok : describes F g out)
    {block leaf} (hb : block∈out.2) (hc : leaf∈block) : leaf.length=4 := by
  have b : block.map (List.map xy)∈PlacedCells.expected (GraphShape.template g) (bound F g.raw) := by
    rw [←ok.2.1]
    exact List.mem_map.mpr ⟨block,hb,rfl⟩
  have c : leaf.map xy∈block.map (List.map xy):=List.mem_map.mpr ⟨leaf,hc,rfl⟩
  simpa using PlacedCells.four_per_cell (GraphShape.template g) (bound F g.raw) b c

theorem fixed_law (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ} (hm : Measurable f)
    (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ,‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (R : TMCall.Routine) (C k : ℕ),∀ (g : GraphShape.Graph) (P : Grid g),
      RoutingInput.Cubic P.g → bars (drawing P)=(GraphShape.template g).D →
      let w:=CellRows.tape P
      ∃ out : Rich,describes F g out ∧ GridTheorem.Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨F,μ,hμ,_,v⟩:=from_law ν hm pos upper radial density tail
  let := hμ
  exact ⟨F,produces F ν μ v⟩

end MostLikelyDelaunay.RichOutput
