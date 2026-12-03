-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.DictPoint
import MostLikelyDelaunay.DictShape
import MostLikelyDelaunay.AmpGeometry
import MostLikelyDelaunay.DictOracle

namespace MostLikelyDelaunay.DictBlock
open LayoutCode BinaryOps DictPoint ExtractTypes DictShape
open GridCurves Marks Probability GeomTemplate
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev Data := N × (List Point × DictShape.Shape)
abbrev Arg := Data × (ℕ × Enumerated.Entry)

def rowOp : Op (Context × NamedRow) Row :=
  snd.L.pair (((fst.pair snd.R.L).comp cellQ).pair ((fst.pair snd.R.R).comp cellQ.mapE))

def blockOp : Op Arg ExtractTypes.Block :=
  let x:=fst.R.L
  let h:=(fst.L.pair snd.L).comp stepOp
  let t:=snd.R.L.comp SitePowers.dyadic
  let u:=snd.R.R.L.comp SitePowers.dyadic
  let a:=x.pair (h.pair t)
  let b:=x.pair (h.pair u)
  ((a.pair fst.R.R.L).comp rowOp.mapE).pair ((b.pair fst.R.R.R).comp cellQ.mapE)

def quartet (xs : List Point) (r : ℕ) (i : Fin n) (c : CellRealization.Cell) : DecoderProgram.Quartet :=
  fun k=>xs.idxOf (GeometryLabels.site (GeometryAssembly.moveCell r i c) k)
def readRow (f : CellRealization.Cell→DecoderProgram.Quartet)
    (p : ℕ × (CellRealization.Cell × List CellRealization.Cell)) : DecoderProgram.Row :=
  ⟨p.1,f p.2.1,p.2.2.map f⟩

theorem row_value (xs : List Point) (r : ℕ) (i : Fin n) (j : ℕ) (z : NamedRow) :
    rval (rowOp.val ((xs,step ⟨r⟩ i.val,SitePowers.dyadic.val j),z))=
      readRow (quartet xs r i) (view (Enumerated.scale j) z) := by
  let c:=(xs,step ⟨r⟩ i.val,SitePowers.dyadic.val j)
  change DecoderProgram.Row.mk z.1.n (qval (cellQ.val (c,z.2.1)))
    ((z.2.2.map (fun a=>cellQ.val (c,a))).map qval)=_
  have h (a : Tagged) : qval (cellQ.val (c,a))=quartet xs r i (interpret (Enumerated.scale j) a):=computed ..
  simp only [readRow,view,List.map_map,Function.comp_def,h]

attribute [local irreducible] GridSparseLabels.names GeomTable.table GeomTable.sites Probability.rows

theorem canonical {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (b : GeomTemplate.Block cap) (ss : DictShape.Shape)
    (cycles : ss.1.map (view (t b))=List.ofFn (spec A.D (Original.label raw) (t b)))
    (edges : ss.2.map (interpret (u b))=List.ofFn (fun e=>actualCell A.D (t b) (u b) (.inr e))) :
    let r:=Separate.radius (GeomTable.p raw cap) (GeomTable.c raw cap)
    let xs:=GeomTable.sites raw cap
    bval (blockOp.val ((⟨r⟩,xs,ss),b.val,(GeomTable.table cap).get b))=
      DecoderRepresentation.blockOf raw A.D A.contacts (DictOracle.numeric A b) := by
  intro r xs
  let e:=(GeomTable.table cap).get b
  let ctxt (j : ℕ):Context:=(xs,step ⟨r⟩ b.val,SitePowers.dyadic.val j)
  let f:=quartet xs r b
  have nc (a : Cells A.D) : f (actualCell A.D (t b) (u b) a)=DictOracle.numeric A b a := rfl
  have one (i : Fin (GridSparseLabels.names raw).length) :
      readRow f (spec A.D (Original.label raw) (t b) i)=
        DecoderRepresentation.rowOf raw A.D A.contacts (DictOracle.numeric A b) i := by
    have mark : designatedRow A.D i=Probability.window A.D (Probability.marked A.D A.contacts i):=
      (recover A.D _ (designated_mem A.D A.contacts i)).symm
    change DecoderProgram.Row.mk _ (f (CycleRecords.cycleRecord _ (designatedRow _ _)))
      (((rows A.D i).map _).map f)=_
    rw [mark,List.map_map]
    have mapEq : ((rows A.D i).map (f ∘ CycleRecords.cycleRecord (t b)))=
        (List.finRange (rows A.D i).length).map (fun j=>DictOracle.numeric A b (.inl ⟨i,j⟩)) := by
      rw [←List.ofFn_eq_map]
      simp_rw [←nc]
      change _=List.ofFn (fun j=>f (CycleRecords.cycleRecord (t b) ((rows A.D i).get j)))
      simpa only [List.map_ofFn,Function.comp_def] using
        congrArg (List.map (f ∘ CycleRecords.cycleRecord (t b))) (List.ofFn_get (rows A.D i)).symm
    rw [mapEq]
    rfl
  change DecoderProgram.Block.mk ((ss.1.map (fun z=>rowOp.val (ctxt e.1,z))).map rval)
    ((ss.2.map (fun z=>cellQ.val (ctxt e.2.1,z))).map qval)=_
  have c (z : NamedRow) : rval (rowOp.val (ctxt e.1,z))=readRow f (view (t b) z):=row_value ..
  have q (z : Tagged) : qval (cellQ.val (ctxt e.2.1,z))=f (interpret (u b) z):=computed ..
  simp only [List.map_map,Function.comp_def,c,q]
  have C:=congrArg (List.map (readRow f)) cycles
  have E:=congrArg (List.map f) edges
  simp only [List.map_map,List.map_ofFn,Function.comp_def,one,nc] at C E
  rw [C,E]
  simp only [DecoderRepresentation.blockOf,List.ofFn_eq_map]

end MostLikelyDelaunay.DictBlock
