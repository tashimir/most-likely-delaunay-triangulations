-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.DictBlock
import MostLikelyDelaunay.AmpAllCode

namespace MostLikelyDelaunay.DictGrid
open LayoutCode LayoutLists BinaryOps Marks CellRows
open PlaneLayoutGrid PlaneLayoutDrawing SiteFractions GeomTable SingleSchedule GraphShape
open GridAssembly (Grid)
open ExtractTypes (Block bval)
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

abbrev Input := List N × Data
def bulk : Op ((ℕ×ℕ) × (MarkCells.CellOutput × DictShape.Shape)) (List Block) :=
  let placed:=(fst.pair snd.L).comp AmpGeometry.assemble
  let complete:=placed.L.R.comp (CompletionTape.complete.comp (OpMap BoxNumbers.pointOut))
  let data:=placed.L.L.pair (complete.pair snd.R)
  (data.pair (fst.comp AmpGeometryRows.indexedEntries)).comp DictBlock.blockOp.mapE

def grid (F : Constants) (d : ℕ) : Op Input (List Block) :=
  let h:=snd.comp (AmpFront.header F d)
  let entries:=h.L.R.pair h.R.R
  let payload:=(snd.comp GridCells.records).pair DictShape.shapes
  branch (snd.comp GridAssembly.isEmpty) (konst ([] : List Block)) ((entries.pair payload).comp bulk)

attribute [local irreducible] DictOracle.dictionary GeomTable.sites GeomTable.table GraphShape.template
  Marked.marks GridSparseLabels.names

open scoped DictPrimitives in
private theorem prepared (F : Constants) (d : ℕ) (g : Graph) (ne : g.raw≠[]) :
    let u:=(ScheduleFront.run F d g.raw).val
    let c:=key u.cap u.reps
    (RepeatedConstruction.prepare F d g.raw).val.2=DictOracle.dictionary (cap:=c) (template g) (List.finRange (table c).length) := by
  intro u c
  let A:=template g
  let rad:ℚ:=RepeatedDictExact.radius (raw:=g.raw) c
  let e₀ : MachineFront.Early:=⟨u.m,c,ShapeData.target g.raw A.D,((rad,(P g.raw c,S g.raw c)),sites g.raw c),scales c⟩
  let e : RepeatedMachine.Early:=⟨e₀,u.h⟩
  have ev : (RepeatedConstruction.early F d g.raw).val=e := by
    change RepeatedMachine.Early.mk (PrepEarly.run g.raw u.m u.cap u.reps).val u.h=e
    rw [PrepEarly.evaluated g];rfl
  have tt : (RepeatedMachine.tables e).val=(DictOracle.dictionary (cap:=c) A (List.finRange (table c).length),Marked.marks A c):=
    PrepDict.evaluated A c
  have packet : (RepeatedConstruction.prepare F d g.raw).val.2 =
      (RepeatedMachine.tables (RepeatedConstruction.early F d g.raw).val).val.1 := by
    simp only [RepeatedConstruction.prepare,ite_eq_right ne,RepeatedMachine.finish]
  exact packet.trans ((congrArg (fun v=>(RepeatedMachine.tables v).val.1) ev).trans (congrArg Prod.fst tt))

attribute [local irreducible] AmpGeometry.assemble CompletionTape.complete GridCells.records DictShape.shapes
  AmpFront.header DictBlock.blockOp

theorem grid_value (F : Constants) (d : ℕ) (g : Graph) (p : Grid g) (hc : RoutingInput.Cubic p.g)
    (barsEq : bars (drawing p)=(template g).D) (ns : List N) (hn : ns.map N.n=GridSparseLabels.names g.raw) :
    ((grid F d).val (ns,points p,edges p)).map bval=(RepeatedConstruction.prepare F d g.raw).val.2 := by
  let A:=template g
  let w:Data:=(points p,edges p)
  have len : (edges p).length=g.raw.length:=by simp [CellRows.edges,GridSparseLabels.encoded]
  by_cases he:g.raw=[]
  · have hh:(edges p).length=0:=by rw [len,he];rfl
    change (if (if (edges p).length=0 then true else false) then [] else _).map bval=_
    rw [ite_eq_left hh,ite_eq_left (rfl : true=true)]
    change []=(RepeatedConstruction.prepare F d g.raw).val.2
    rw [he];rfl
  · have ge:(edges p).length≠0:=by rw [len];exact fun h=>he (List.length_eq_zero_iff.mp h)
    let u:=(ScheduleFront.run F d g.raw).val
    let c:=key u.cap u.reps
    let s:=GridCells.records.val w
    let v:=DictShape.shapes.val (ns,w)
    let out:=AmpGeometry.assemble.val ((u.cap,u.reps),s)
    have cc : GridAssembly.localCells A s := by
      constructor
      · intro t l;rw [←barsEq];exact (GridCells.canonical p hc t l).1
      · intro t;rw [←barsEq];exact (GridCells.canonical p hc t t).2
    have geo:=AmpGeometry.canonical A s u.cap u.reps cc.1 cc.2
    have good:=AmpGeometry.coordinates_good s u.cap u.reps
    have xs:= (CompletionTape.coordinates out.1.2.1 out.1.2.2 good.1 good.2).2
    change _=CompletionTheorem.output _ _ at xs
    rw [show out.1.2.1.map xy=P g.raw c from congrArg Prod.fst geo.2.1,
      show out.1.2.2.map xy=S g.raw c from congrArg Prod.snd geo.2.1] at xs
    have rEq : out.1.1=N.mk (Separate.radius (GeomTable.p g.raw c) (GeomTable.c g.raw c)) :=
      congrArg N.mk geo.1
    have xEq : (CompletionTape.complete.val out.1.2).map BoxNumbers.pointOut.val=sites g.raw c:=by
      rw [GeomTable.sites];exact xs
    have sz : g.raw.length=(GridSparseLabels.encoded g.raw).length:=by simp [GridSparseLabels.encoded]
    have h := AmpFront.via_raw F d p g.raw rfl sz
    change (if (if (edges p).length=0 then true else false) then [] else
      bulk.val ((((AmpFront.header F d).val (points p,edges p)).1.2,((AmpFront.header F d).val (points p,edges p)).2.2),s,v)).map bval=_
    rw [ite_eq_right ge,h,prepared F d g he]
    change ((AmpGeometryRows.indexedEntries.val (u.cap,u.reps)).map
      (fun z=>DictBlock.blockOp.val ((out.1.1,(CompletionTape.complete.val out.1.2).map BoxNumbers.pointOut.val,v),z))).map bval=_
    rw [rEq,xEq,AmpGeometryRows.tagged,List.map_ofFn,List.map_ofFn]
    let labels:=Original.label g.raw
    have nm : ns.map N.n=List.ofFn (fun i=>labels i) := by change _=List.ofFn (GridSparseLabels.names g.raw).get;rw [List.ofFn_get,hn]
    have one (b : GeomTemplate.Block c) := DictShape.canonical p hc ns labels nm (GeomTemplate.t b) (GeomTemplate.u b)
    rw [DictOracle.dictionary]
    change List.ofFn _=List.map _ (List.finRange _)
    rw [←List.ofFn_eq_map]
    congr 1;funext b
    apply DictBlock.canonical
    · rw [←barsEq];exact (one b).1
    · rw [←barsEq];exact (one b).2

end MostLikelyDelaunay.DictGrid
