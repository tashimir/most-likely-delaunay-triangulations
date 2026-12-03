-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridAssembly
import MostLikelyDelaunay.CellFromEdges
import MostLikelyDelaunay.CellHalting

namespace MostLikelyDelaunay.GridTheorem
open WordMachine TMTable TMCall LayoutCode GridAssembly
open SingleSchedule PlaneLayoutGrid PlaneLayoutDrawing MeasureTheory
set_option maxRecDepth 4096
attribute [local irreducible] GridAssembly.program CellFromEdges.drawTape

def Halted (R : Routine) (w : Word) (fuel : ℕ) (out : Word) : Prop :=
  ∃ n last,n≤fuel ∧ Runs R.control n (start (compile R.control 0) w []) last ∧
    R.control (key last)=none ∧ last.outRev.reverse=out

theorem produces (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ) :
    ∃ (R : Routine) (C k : ℕ), ∀ (g : GraphShape.Graph) (p : Grid g),
      RoutingInput.Cubic p.g → bars (drawing p)=(GraphShape.template g).D →
      let w:=CellRows.tape p
      ∃ out : Output,agrees F g out ∧ Halted R w (C*(w.length+1)^k) (enc out) := by
  let m:=(program F).tm
  obtain ⟨C,k,time⟩:=CellHalting.polynomial_steps m
  refine ⟨CellHalting.routine m,C,k,?_⟩
  intro g p cubic ok w
  let out:=(program F).val (CellRows.points p,CellRows.edges p)
  refine ⟨out,value F ν μ V g p cubic ok,?_⟩
  obtain ⟨n,z,le,path,halt,e⟩:=time w []
  exact ⟨n,z,by simpa using le,path,halt,e.trans ((program F).run _)⟩

def edges (F : Constants) := Compose.machine CellFromEdges.drawTape (program F).tm

theorem from_graph (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ) :
    ∃ (R : Routine) (C k : ℕ), ∀ (w : Word) (hw : ClassesEncoding.Legal w),
      let g : GraphShape.Graph:=⟨(ClassesEncoding.decode w).val.1,hw.1,hw.2.1,hw.2.2⟩
      ∃ out : Output,agrees F g out ∧ Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨C,k,time⟩:=CellHalting.polynomial_steps (edges F)
  refine ⟨CellHalting.routine (edges F),C,k,?_⟩
  intro w hw g
  obtain ⟨p,_,h,eq,d⟩:=CellFromEdges.decoded_drawing w hw
  let out:=(program F).val (CellRows.points p.grid,CellRows.edges p.grid)
  refine ⟨out,value F ν μ V g p.grid h eq,?_⟩
  obtain ⟨n,z,le,path,halt,ans⟩:=time w []
  have written : (execute (edges F) w []).val=enc out := by
    unfold edges
    rw [Compose.exact_result,d]
    exact (program F).run (CellRows.points p.grid,CellRows.edges p.grid)
  exact ⟨n,z,by simpa using le,path,halt,ans.trans written⟩

theorem fixed_law (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ} (hm : Measurable f)
    (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ,‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (R : Routine) (C k : ℕ), ∀ (g : GraphShape.Graph) (p : Grid g),
      RoutingInput.Cubic p.g → bars (drawing p)=(GraphShape.template g).D →
      let w:=CellRows.tape p
      ∃ out : Output,agrees F g out ∧ Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨F,μ,hμ,_,v⟩:=from_law ν hm pos upper radial density tail
  let := hμ
  exact ⟨F,produces F ν μ v⟩

end MostLikelyDelaunay.GridTheorem
