-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GridAssembly
import MostLikelyDelaunay.AmpFront
import MostLikelyDelaunay.AmpGeometry
import MostLikelyDelaunay.AmpFinish

namespace MostLikelyDelaunay.AmpAssembly
open LayoutCode GridCells MarkCells SiteFractions SiteFields
open SingleSchedule CandidateTemplate Marks GeomTable
open CellRows (Data points edges)
open CoordinateWriter (Raw coords)
open GridAssembly (Grid localCells isEmpty emptyWord)
open PlaneLayoutGrid
open PlaneLayoutDrawing (bars)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

attribute [local irreducible] AmpFinish.fromData AmpGeometry.assemble CompletionTape.complete
  AmpFront.header GridCells.records CoordinateWriter.coords
  SingleSchedule.bound SingleSchedule.beta ProbSchedule.tolerance GeomTable.P GeomTable.S
  GraphShape.template Marked.marks ProbSemantic.geometric

abbrev Input := AmpFront.DataHeader × CellOutput
abbrev Output := GridAssembly.Output

def bulk (F : Constants) : Op Input (List RawMark × List XY) :=
  let params : Op Input (ℕ×ℕ) := fst.L.R.pair fst.R.R
  let b:=(params.pair snd).comp AmpGeometry.assemble
  let c : Op AmpGeometry.Output (List XY) := fst.R.comp CompletionTape.complete
  let z : Op AmpGeometry.Output (List XY × List XY × List RawMark) := fst.R.R.pair (c.pair snd)
  b.R.pair ((fst.pair (b.comp z)).comp (AmpFinish.fromData F))

def data (F : Constants) (k : ℕ) : Op Data Input := (AmpFront.header F k).pair records
def program (F : Constants) (k : ℕ) : Op Data Output :=
  let rest:=(data F k).comp (bulk F)
  let fields:=rest.L.pair (rest.R.comp coords)
  records.pair (BinaryOps.branch isEmpty (konst ([],emptyWord)) fields)

theorem empty_val (F : Constants) (k : ℕ) (ps : List CellRows.Pos) :
    (program F k).val (ps,[])= (records.val (ps,[]),[],emptyWord) := rfl

theorem bulk_value {raw : List GridEdgeListProducer.Arc} (A : Template raw) (F : Constants)
    (s : CellOutput) (cap reps H : ℕ) (localData : localCells A s)
    (hg : 0<F.tailPower) (hn : 0<(sites raw (key cap reps)).length) (hb : 0<beta F raw)
    (ht : 0<ProbSchedule.tolerance F A (key cap reps) (RepeatedSchedule.target H)) :
    let out:=(bulk F).val (((Suitable.budget raw,cap),H,reps),s)
    out.1.map mark=Marked.marks A (key cap reps) ∧ (∀ p∈out.2,good p) ∧
    out.2.map xy=List.ofFn (ProbSemantic.geometric F A (key cap reps) (RepeatedSchedule.target H)).centres := by
  let z:=AmpGeometry.assemble.val ((cap,reps),s)
  have ⟨_,es,ma,mok⟩:=AmpGeometry.canonical A s cap reps localData.1 localData.2
  obtain ⟨pg,cg⟩:=AmpGeometry.coordinates_good s cap reps
  have ⟨ok,eq⟩:=CompletionTape.coordinates z.1.2.1 z.1.2.2 pg cg
  have both : (z.1.2.1.map xy,z.1.2.2.map xy)=(P raw (key cap reps),S raw (key cap reps)):=es
  have pe:=congrArg Prod.fst both
  have ce:=congrArg Prod.snd both
  dsimp only [Prod.fst,Prod.snd] at pe ce
  rw [pe,ce] at eq
  exact ⟨ma,AmpFinish.canonical A F cap reps H z.1.2.2 (CompletionTape.complete.val z.1.2) z.2
    ce eq ma mok ok hg hn hb ht⟩

def allMarks (F : Constants) (k : ℕ) (g : GraphShape.Graph) :=
  if g.raw=[] then [] else Marked.marks (GraphShape.template g) (RepeatedCorrect.code F k g)

def agrees (F : Constants) (k : ℕ) (g : GraphShape.Graph) (out : Output) : Prop :=
  localCells (GraphShape.template g) out.1 ∧ out.2.1.map mark=allMarks F k g ∧
  out.2.2.bits=QueryWriter.coordList (List.ofFn (RepeatedCorrect.semantic F k g).centres)

open MeasureTheory in
theorem value (F : Constants) (k : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Valid F ν μ) (g : GraphShape.Graph) (p : Grid g) (hc : RoutingInput.Cubic p.g)
    (barsEq : bars (drawing p)=(GraphShape.template g).D) :
    agrees F k g ((program F k).val (points p,edges p)) := by
  let A:=GraphShape.template g
  let w:Data:=(points p,edges p)
  let s:=records.val w
  have both : localCells A s := by
    constructor
    · intro t u;rw [←barsEq];exact (GridCells.canonical p hc t u).1
    · intro t;rw [←barsEq];exact (GridCells.canonical p hc t t).2
  refine ⟨both,?_⟩
  have len : (edges p).length=g.raw.length:=by simp [edges,GridSparseLabels.encoded]
  by_cases empty:g.raw=[]
  · have e : edges p=[]:=List.length_eq_zero_iff.mp (by rw [len,empty];rfl)
    rw [e,empty_val]
    have sem : RepeatedCorrect.semantic F k g=RadialCorrectness.empty:=ite_eq_left empty
    refine ⟨(ite_eq_left empty : allMarks F k g=[]).symm,?_⟩
    exact congrArg (fun I : RadialCorrectness.Instance=>QueryWriter.coordList (List.ofFn I.centres)) sem.symm
  · have non : (edges p).length≠0:=by rw [len];exact fun h=>empty (List.length_eq_zero_iff.mp h)
    have sz:g.raw.length=(GridSparseLabels.encoded g.raw).length:=by simp [GridSparseLabels.encoded]
    let m:=Suitable.budget g.raw
    let cap:=bound F g.raw
    let plan:=RepeatedCorrect.parameters F k g
    have cnt:=AmpFront.exact_header F k p g.raw rfl sz V.exponent_pos V.c_pos
    have nv:=mt (Specification.no_vertices g.raw).1 empty
    let v : Fin (GridSparseLabels.names g.raw).length:=⟨0,Nat.pos_of_ne_zero nv⟩
    have repPos : 0<plan.reps:=RepeatedSchedule.positive F k m cap
    obtain ⟨hn,hb,ht⟩:=AmpFinish.positivity A F ν μ V g.degree g.simple v plan.h plan.reps repPos
    let input:Input:=(((m,cap),plan.h,plan.reps),s)
    let z:=(bulk F).val input
    obtain ⟨me,ok,xyEq⟩:=bulk_value A F s cap plan.reps plan.h both V.tail_pos hn hb ht
    have ce : (coords.val z.2).bits=QueryWriter.coordList (z.2.map xy) := by
      have w:=CoordinateWriter.coordinates z.2 ok
      rw [coords.run] at w;exact w
    have empty_flag : isEmpty.val w=false:=by
      change (if (edges p).length=0 then true else false)=false
      simp [non]
    have prep : (data F k).val w=input:=congrArg (fun v=>(v,s)) cnt
    change ((if isEmpty.val w then ([],emptyWord) else
      (((bulk F).val ((data F k).val w)).1,coords.val ((bulk F).val ((data F k).val w)).2))).1.map mark=_ ∧
      ((if isEmpty.val w then ([],emptyWord) else
      (((bulk F).val ((data F k).val w)).1,coords.val ((bulk F).val ((data F k).val w)).2))).2.bits=_
    rw [empty_flag,prep]
    have sem : RepeatedCorrect.semantic F k g=
        ProbSemantic.geometric F A (key cap plan.reps) (RepeatedSchedule.target plan.h):=ite_eq_right empty
    refine ⟨me.trans (ite_eq_right empty : allMarks F k g=_).symm,?_⟩
    exact (ce.trans (congrArg QueryWriter.coordList xyEq)).trans
      (congrArg (fun I : RadialCorrectness.Instance=>QueryWriter.coordList (List.ofFn I.centres)) sem.symm)

end MostLikelyDelaunay.AmpAssembly
