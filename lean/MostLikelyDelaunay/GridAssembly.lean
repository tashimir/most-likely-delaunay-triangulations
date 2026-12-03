-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteFinish
import MostLikelyDelaunay.SiteSeparated
import MostLikelyDelaunay.CompletionTape
import MostLikelyDelaunay.GridCells
import MostLikelyDelaunay.Specification

namespace MostLikelyDelaunay.GridAssembly
open LayoutCode GridCells MarkCells SiteFractions SiteFields
open SingleSchedule CandidateTemplate Enumerated Marks
open CellRows (Data points edges)
open CoordinateWriter (Raw coords)
open PlaneLayoutGrid PlaneLayoutDrawing
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
attribute [local irreducible] SiteFinish.fromData SiteSeparated.assemble CompletionTape.complete
  SiteBudget.pairOf GridCells.records CoordinateWriter.coords
  SingleSchedule.bound SingleSchedule.beta SingleSchedule.tolerance Enumerated.P Enumerated.S
  Enumerated.sites GraphShape.template GeometryMarked.marks SingleGuard.geometric

abbrev Input := (ℕ×ℕ)×CellOutput
abbrev Output := CellOutput × (List RawMark × Raw)

def bulk (F : Constants) : Op Input (List RawMark×List XY) :=
  let b:=(fst.R.pair snd).comp SiteSeparated.assemble
  let c : Op SiteSeparated.Output (List XY):=fst.R.comp CompletionTape.complete
  let z : Op SiteSeparated.Output (List XY × List XY × List RawMark):=fst.R.R.pair (c.pair snd)
  b.R.pair ((fst.pair (b.comp z)).comp (SiteFinish.fromData F))

def data (F : Constants) : Op Data Input := (SiteBudget.pairOf F).pair records

def isEmpty : Op Data Bool := Op.test injectNat (snd.comp length) (konst 0) (konst true) (konst false)
def emptyWord : Raw := ⟨QueryWriter.coordList (List.ofFn RadialCorrectness.empty.centres)⟩

def program (F : Constants) : Op Data Output :=
  let rest:=(data F).comp (bulk F)
  let fields:=rest.L.pair (rest.R.comp coords)
  records.pair (BinaryOps.branch isEmpty (konst ([],emptyWord)) fields)

theorem empty_val (F : Constants) (ps : List CellRows.Pos) :
    (program F).val (ps,[])= (records.val (ps,[]),[],emptyWord) := rfl

theorem bulk_value {raw : List GridEdgeListProducer.Arc} (A : Template raw) (F : Constants) (s : CellOutput)
    (cells : ∀ t u : ℚ,s.1.1.map (interpret t)++s.1.2.map (interpret u)=CellRealization.records A.D t u)
    (ms : ∀ t : ℚ,s.2.map (interpret t)=List.ofFn (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow A.D v)))
    (hg : 0<F.tailPower) (hn : 0<(sites raw (bound F raw)).length) (hb : 0<beta F raw) (ht : 0<tolerance F A) :
    let out:=(bulk F).val ((Suitable.budget raw,bound F raw),s)
    out.1.map mark=GeometryMarked.marks A (bound F raw) ∧
    (∀ p∈out.2,good p) ∧ out.2.map xy=List.ofFn (SingleGuard.geometric A F).centres := by
  let cap:=bound F raw
  let z:=SiteSeparated.assemble.val (cap,s)
  have ⟨_,es,ma,mok⟩:=SiteSeparated.canonical A s cap cells ms
  obtain ⟨pg,cg⟩:=SiteSeparated.coordinates_good s cap
  have ⟨ok,eq⟩:=CompletionTape.coordinates z.1.2.1 z.1.2.2 pg cg
  have both : (z.1.2.1.map xy,z.1.2.2.map xy)=(P raw cap,S raw cap):=es
  have pe:=congrArg Prod.fst both
  have ce:=congrArg Prod.snd both
  dsimp only [Prod.fst,Prod.snd] at pe ce
  rw [pe,ce] at eq
  rw [←Enumerated.sites] at eq
  exact ⟨ma,SiteFinish.canonical A F z.1.2.2 (CompletionTape.complete.val z.1.2) z.2
    ce eq ma mok ok hg hn hb ht⟩

abbrev Grid (g : GraphShape.Graph) :=
  GridInput (GridSparseLabels.names g.raw).length (GridSparseLabels.encoded g.raw).length

def localCells {raw : List GridEdgeListProducer.Arc} (A : Template raw) (s : CellOutput) :=
  (∀ t u : ℚ,s.1.1.map (interpret t)++s.1.2.map (interpret u)=CellRealization.records A.D t u) ∧
  (∀ t : ℚ,s.2.map (interpret t)=List.ofFn (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow A.D v)))

def allMarks (F : Constants) (g : GraphShape.Graph) :=
  if g.raw=[] then [] else GeometryMarked.marks (GraphShape.template g) (bound F g.raw)

def agrees (F : Constants) (g : GraphShape.Graph) (out : Output) : Prop :=
  localCells (GraphShape.template g) out.1 ∧ out.2.1.map mark=allMarks F g ∧
  out.2.2.bits=QueryWriter.coordList (List.ofFn (Specification.semantic F g).centres)

open MeasureTheory in
set_option maxHeartbeats 1800000 in
theorem value (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Valid F ν μ) (g : GraphShape.Graph) (p : Grid g) (hc : RoutingInput.Cubic p.g)
    (barsEq : bars (drawing p)=(GraphShape.template g).D) :
    agrees F g ((program F).val (points p,edges p)) := by
  let A:=GraphShape.template g
  let w:Data:=(points p,edges p)
  let s:=records.val w
  have both : localCells A s := by
    constructor
    · intro t u;rw [←barsEq];exact (GridCells.canonical p hc t u).1
    · intro t;rw [←barsEq];exact (GridCells.canonical p hc t t).2
  refine ⟨both,?_⟩
  have len : (edges p).length=g.raw.length := by
    simp [CellRows.edges,GridSparseLabels.encoded]
  by_cases empty:g.raw=[]
  · have e : edges p=[]:=List.length_eq_zero_iff.mp (by rw [len,empty];rfl)
    rw [e,empty_val]
    have sem : Specification.semantic F g=RadialCorrectness.empty:=ite_eq_left empty
    refine ⟨(ite_eq_left empty : allMarks F g=[]).symm,?_⟩
    exact congrArg (fun I : RadialCorrectness.Instance=>QueryWriter.coordList (List.ofFn I.centres)) sem.symm
  · have non : (edges p).length≠0:=by rw [len];exact fun h=>empty (List.length_eq_zero_iff.mp h)
    have sz : g.raw.length=(GridSparseLabels.encoded g.raw).length:=by simp [GridSparseLabels.encoded]
    have cnt:=SiteBudget.exact F p g.raw rfl sz V.exponent_pos V.c_pos
    have nv:=mt (Specification.no_vertices g.raw).1 empty
    let v : Fin (GridSparseLabels.names g.raw).length:=⟨0,Nat.pos_of_ne_zero nv⟩
    obtain ⟨hn,hb,ht⟩:=SiteFinish.positivity A F ν μ V g.degree g.simple v
    let input : Input:=((Suitable.budget g.raw,bound F g.raw),s)
    let z:=(bulk F).val input
    obtain ⟨me,ok,xyEq⟩:=bulk_value A F s both.1 both.2 V.tail_pos hn hb ht
    have ce : (coords.val z.2).bits=QueryWriter.coordList (z.2.map xy) := by
      have w:=CoordinateWriter.coordinates z.2 ok
      rw [coords.run] at w;exact w
    have empty_flag : isEmpty.val w=false:=by
      change (if (edges p).length=0 then true else false)=false
      simp [non]
    have prep : (data F).val w=input:=congrArg (fun v=>(v,s)) cnt
    change ((if isEmpty.val w then ([],emptyWord) else
      (((bulk F).val ((data F).val w)).1,coords.val ((bulk F).val ((data F).val w)).2))).1.map mark=_ ∧
      ((if isEmpty.val w then ([],emptyWord) else
      (((bulk F).val ((data F).val w)).1,coords.val ((bulk F).val ((data F).val w)).2))).2.bits=_
    rw [empty_flag,prep]
    have sem : Specification.semantic F g=SingleGuard.geometric A F:=ite_eq_right empty
    refine ⟨me.trans (ite_eq_right empty : allMarks F g=_).symm,?_⟩
    exact (ce.trans (congrArg QueryWriter.coordList xyEq)).trans
      (congrArg (fun I : RadialCorrectness.Instance=>QueryWriter.coordList (List.ofFn I.centres)) sem.symm)

end MostLikelyDelaunay.GridAssembly
