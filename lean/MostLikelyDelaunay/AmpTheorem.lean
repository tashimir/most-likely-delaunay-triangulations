-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.AmpAssembly
import MostLikelyDelaunay.GridTheorem
import MostLikelyDelaunay.AmpAllCode

namespace MostLikelyDelaunay.AmpTheorem
open WordMachine TMTable TMCall LayoutCode AmpAssembly
open GridAssembly (Grid)
open GridTheorem (Halted)
open SingleSchedule PlaneLayoutGrid PlaneLayoutDrawing MeasureTheory

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

attribute [local irreducible] AmpAssembly.program AmpAssembly.agrees CellFromEdges.drawTape
  CellHalting.routine

theorem produces (F : Constants) (d : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ) :
    ∃ (R : Routine) (C k : ℕ), ∀ (g : GraphShape.Graph) (p : Grid g),
      RoutingInput.Cubic p.g → bars (drawing p)=(GraphShape.template g).D →
      let w:=CellRows.tape p
      ∃ out : Output,agrees F d g out ∧ Halted R w (C*(w.length+1)^k) (enc out) := by
  let m:=(program F d).tm
  obtain ⟨C,k,time⟩:=CellHalting.polynomial_steps m
  refine ⟨CellHalting.routine m,C,k,?_⟩
  intro g p cubic ok w
  let out:=(program F d).val (CellRows.points p,CellRows.edges p)
  refine ⟨out,value F d ν μ V g p cubic ok,?_⟩
  obtain ⟨n,z,le,path,halt,e⟩:=time w []
  exact ⟨n,z,by simpa using le,path,halt,e.trans ((program F d).run _)⟩

def edges (F : Constants) (d : ℕ) := Compose.machine CellFromEdges.drawTape (program F d).tm

attribute [local irreducible] edges

theorem from_graph (F : Constants) (d : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ) :
    ∃ (R : Routine) (C k : ℕ), ∀ (w : Word) (hw : ClassesEncoding.Legal w),
      let g : GraphShape.Graph:=⟨(ClassesEncoding.decode w).val.1,hw.1,hw.2.1,hw.2.2⟩
      ∃ out : Output,agrees F d g out ∧ Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨C,k,time⟩:=CellHalting.polynomial_steps (edges F d)
  refine ⟨CellHalting.routine (edges F d),C,k,?_⟩
  intro w hw g
  obtain ⟨p,_,h,eq,z⟩:=CellFromEdges.decoded_drawing w hw
  let out:=(program F d).val (CellRows.points p.grid,CellRows.edges p.grid)
  refine ⟨out,value F d ν μ V g p.grid h eq,?_⟩
  obtain ⟨n,s,le,path,halt,ans⟩:=time w []
  have written : (execute (edges F d) w []).val=enc out := by
    unfold edges
    rw [Compose.exact_result,z]
    exact (program F d).run (CellRows.points p.grid,CellRows.edges p.grid)
  exact ⟨n,s,by simpa using le,path,halt,ans.trans written⟩

abbrev siteWriter := AmpAllCode.siteWriter

theorem geometric_code (F : Constants) (d : ℕ) : OracleAssembly.GeometryCode F d (siteWriter F d) :=
  AmpAllCode.geometric_code F d

theorem fixed_law (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ} (hm : Measurable f)
    (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ,‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ F : Constants,∀ d,∃ (R : Routine) (C k : ℕ), ∀ (g : GraphShape.Graph) (p : Grid g),
      RoutingInput.Cubic p.g → bars (drawing p)=(GraphShape.template g).D →
      let w:=CellRows.tape p
      ∃ out : Output,agrees F d g out ∧ Halted R w (C*(w.length+1)^k) (enc out) := by
  obtain ⟨F,μ,hμ,_,v⟩:=from_law ν hm pos upper radial density tail
  let := hμ
  exact ⟨F,fun d=>produces F d ν μ v⟩

end MostLikelyDelaunay.AmpTheorem
