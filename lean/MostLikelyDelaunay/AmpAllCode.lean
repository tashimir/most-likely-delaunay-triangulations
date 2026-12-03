-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.AmpAssembly
import MostLikelyDelaunay.CellFromEdges
import MostLikelyDelaunay.OracleAssembly
import MostLikelyDelaunay.AmpAllFinish

namespace MostLikelyDelaunay.AmpAllCode
open WordMachine LayoutCode GridCells MarkCells SiteFractions
open SingleSchedule CandidateTemplate Marks GeomTable
open CellRows (Data points edges)
open GridAssembly (Grid localCells isEmpty emptyWord)
open CoordinateWriter (Raw coords)
open PlaneLayoutGrid
open PlaneLayoutDrawing (bars)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

attribute [local irreducible] AmpAllFinish.fromData AmpGeometry.assemble CompletionTape.complete
  GridCells.records CoordinateWriter.coords GeomTable.P GeomTable.S
  GraphShape.template Marked.marks

def bulk (F : Constants) : Op AmpAssembly.Input (List XY) :=
  let params : Op AmpAssembly.Input (ℕ×ℕ) := fst.L.R.pair fst.R.R
  let b:=(params.pair snd).comp AmpGeometry.assemble
  let c : Op AmpGeometry.Output (List XY) := fst.R.comp CompletionTape.complete
  let z : Op AmpGeometry.Output (List XY × List XY × List SiteFields.RawMark) := fst.R.R.pair (c.pair snd)
  (fst.pair (b.comp z)).comp (AmpAllFinish.fromData F)

theorem bulk_value (F : Constants) (k : ℕ) (g : GraphShape.Graph) (non : g.raw≠[])
    (s : CellOutput) (localData : localCells (GraphShape.template g) s) :
    let hd:=(ScheduleFront.run F k g.raw).val
    let out:=(bulk F).val (AmpFront.fields hd,s)
    (∀ p∈out,good p) ∧ out.map xy=(RepeatedConstruction.prepare F k g.raw).val.1 := by
  let hd:=(ScheduleFront.run F k g.raw).val
  let cap:=hd.cap
  let reps:=hd.reps
  let A:=GraphShape.template g
  let z:=AmpGeometry.assemble.val ((cap,reps),s)
  have ⟨_,es,ma,mok⟩:=AmpGeometry.canonical A s cap reps localData.1 localData.2
  have ⟨pg,cg⟩:=AmpGeometry.coordinates_good s cap reps
  have ⟨ok,eq⟩:=CompletionTape.coordinates z.1.2.1 z.1.2.2 pg cg
  have both : (z.1.2.1.map xy,z.1.2.2.map xy)=(P g.raw (key cap reps),S g.raw (key cap reps)):=es
  have pe:=congrArg Prod.fst both
  have ce:=congrArg Prod.snd both
  dsimp only [Prod.fst,Prod.snd] at pe ce
  rw [pe,ce] at eq
  exact AmpAllFinish.canonical F k g non z.1.2.2 (CompletionTape.complete.val z.1.2) z.2 ce eq ma mok ok

def program (F : Constants) (d : ℕ) : Op Data Raw :=
  BinaryOps.branch isEmpty (konst emptyWord) ((AmpAssembly.data F d).comp ((bulk F).comp coords))

theorem grid (F : Constants) (d : ℕ) (g : GraphShape.Graph) (p : Grid g) (hc : RoutingInput.Cubic p.g)
    (barsEq : bars (drawing p)=(GraphShape.template g).D) :
    ((program F d).val (points p,edges p)).bits=QueryWriter.coordList (RepeatedConstruction.prepare F d g.raw).val.1 := by
  let w:Data:=(points p,edges p)
  let s:=records.val w
  have len : (edges p).length=g.raw.length:=by simp [edges,GridSparseLabels.encoded]
  have both : localCells (GraphShape.template g) s := by
    constructor
    · intro t u;rw [←barsEq];exact (GridCells.canonical p hc t u).1
    · intro t;rw [←barsEq];exact (GridCells.canonical p hc t t).2
  by_cases empty:g.raw=[]
  · have e : edges p=[]:=List.length_eq_zero_iff.mp (by rw [len,empty];rfl)
    rw [e]
    change emptyWord.bits=_
    rw [empty]
    rfl
  · have non : (edges p).length≠0:=by rw [len];exact fun h=>empty (List.length_eq_zero_iff.mp h)
    have sz:g.raw.length=(GridSparseLabels.encoded g.raw).length:=by simp [GridSparseLabels.encoded]
    let H:=(ScheduleFront.run F d g.raw).val
    let input:AmpAssembly.Input:=(AmpFront.fields H,s)
    have prep : (AmpAssembly.data F d).val w=input:=
      congrArg (fun hd=>(hd,s)) (AmpFront.via_raw F d p g.raw rfl sz)
    have empty_flag : isEmpty.val w=false:=by
      change (if (edges p).length=0 then true else false)=false
      simp [non]
    have ⟨ok,e⟩:=bulk_value F d g empty s both
    change (if isEmpty.val w then emptyWord else coords.val ((bulk F).val ((AmpAssembly.data F d).val w))).bits=_
    rw [empty_flag,prep]
    have v:=CoordinateWriter.coordinates ((bulk F).val input) ok
    rw [coords.run] at v
    exact v.trans (congrArg QueryWriter.coordList e)

def siteWriter (F : Constants) (d : ℕ) : Machine :=
  Compose.machine CellFromEdges.drawTape (program F d).tm

theorem geometric_code (F : Constants) (d : ℕ) : OracleAssembly.GeometryCode F d (siteWriter F d) := by
  intro w hw
  let g : GraphShape.Graph:=⟨(ClassesEncoding.decode w).val.1,hw.1,hw.2.1,hw.2.2⟩
  obtain ⟨p,_,hc,b,draw⟩:=CellFromEdges.decoded_drawing w hw
  rw [siteWriter,Compose.exact_result,draw]
  exact ((program F d).run (CellRows.points p.grid,CellRows.edges p.grid)).trans (grid F d g p.grid hc (by unfold GraphShape.template;exact b))

theorem all_headers : ∀ F d,∃ p,OracleAssembly.GeometryCode F d p :=
  fun F d=>⟨siteWriter F d,geometric_code F d⟩

theorem compilation_of_reply (checker : ∀ F d,∃ check,OracleAssembly.ReplyCode F d check) :
    ClassesNative.Compilation MachineModel.basis :=
  OracleAssembly.compilation_of_geometry_and_reply all_headers checker

end MostLikelyDelaunay.AmpAllCode
