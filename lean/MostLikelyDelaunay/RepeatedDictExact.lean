-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.DictOracle
import MostLikelyDelaunay.DictTables
import MostLikelyDelaunay.Marked

namespace MostLikelyDelaunay.RepeatedDictExact
open FaceCost FaceCost.Code DictPrimitives DictTables GridCurves CycleRecords CellRealization
open BarOutline CycleRecordCost GeometryLabels Probability GeomTemplate Marked
open DecoderRepresentation DictOracle GridSparseLabels GridEdgeListProducer
open scoped DictPrimitives

attribute [local irreducible] GeomTable.sites GeomTable.table GridSparseLabels.names
  Separate.radius Probability.rows Probability.walk Probability.marked

variable {raw : List Arc} (A : Template raw) {cap : ℕ}

def namedRow (i : Fin (names raw).length) : Named :=
  ((names raw).get i,start (VisibilityOutline.outline A.D i),walk A.D i)
def shape : ShapeData := (List.ofFn (namedRow A),LayoutBitBound.bridges A.D)
def radius (cap : ℕ) := Separate.radius (GeomTable.p raw cap) (GeomTable.c raw cap)
def config (b : Block cap) : Config := (((radius (raw:=raw) cap:ℤ)+2)*b.val,t b,u b,field b)

private def move (x : ℤ) (c : Cell) : Cell := {c with pos:=(c.pos.1+x,c.pos.2)}

private theorem transl [Width X] (dx : Code X ℤ) (c : Code X Cell) (x : X) :
    (translated dx c).val x=move (dx.val x) (c.val x) := rfl

private theorem row_value (b : Block cap) (v : Fin (names raw).length) :
    rowData.val (((config (raw:=raw) b,GeomTable.sites raw cap),shape A),namedRow A v)=
    (rowOf raw A.D A.contacts (numeric A b) v,record A b v) := by
  let xs:=GeomTable.sites raw cap
  let dx:=(config (raw:=raw) b).1
  let mk:=fun w : Window => move dx (cycleRecord (t b) w)
  let get:=fun c : Cell=>quartetC.val (xs,c)
  have emit (w : Window) : (emitter.val (t b,w))=cycleRecord (t b) w := emitter_exact ..
  have matchAt (i : Id A.D v) : get (mk (window A.D i))=numeric A b (.inl ⟨v,i⟩) := by
    funext j
    exact quartet_val xs _ j
  have markEq : window A.D (marked A.D A.contacts v)=designatedRow A.D v := by unfold marked; exact recover ..
  have value := designated_at A.D v
  let source:=start (VisibilityOutline.outline A.D v)
  change windowAtStart.val source=designatedRow A.D v at value
  let wk:=walk A.D v
  let label:=(names raw).get v
  let mark:=move dx (emitter.val (t b,windowAtStart.val source))
  change (DecoderProgram.Row.mk label (get mark) (
    ((windowCode.val wk).map (fun w=>move dx (emitter.val (t b,w)))).map get),
    mark,field b)=_
  have markCorrect : mark=mk (window A.D (marked A.D A.contacts v)) := by
    dsimp only [mark,mk];rw [value,emit,markEq]
  rw [markCorrect]
  unfold rowOf record
  change (DecoderProgram.Row.mk label (get (mk _)) _,mk _,field b)=(DecoderProgram.Row.mk label _ _,mk _,field b)
  rw [matchAt]
  congr 2
  have win : windowCode.val wk=rows A.D v := by unfold rows; rfl
  rw [win]
  rw [List.map_map,←List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h j
    simp only [List.getElem_map,List.getElem_ofFn,Function.comp_apply]
    rw [emit]
    exact matchAt ⟨i,by simpa using h⟩

private theorem bridge_value (b : Block cap) (e : Fin (encoded raw).length) :
    bridgeData.val (((config (raw:=raw) b,GeomTable.sites raw cap),shape A),
      RouteGeometry.bridge (OrthogonalVisibility.corridor A.D e))=numeric A b (.inr e) := by
  funext j
  exact quartet_val _ _ j

private theorem block_value (b : Block cap) :
    oneBlock.val ((config (raw:=raw) b,GeomTable.sites raw cap),shape A)=
    (blockOf raw A.D A.contacts (numeric A b),List.ofFn (record A b)) := by
  let z:=((config (raw:=raw) b,GeomTable.sites raw cap),shape A)
  have eq : (shape A).1.map (fun v=>rowData.val (z,v)) =
      List.ofFn (fun i=>(rowOf raw A.D A.contacts (numeric A b) i,record A b i)) := by
    unfold shape;rw [List.map_ofFn];apply congrArg List.ofFn;funext i;exact row_value A b i
  have br : (shape A).2.map (fun p=>bridgeData.val (z,p))=List.ofFn (fun e=>numeric A b (.inr e)) := by
    change (LayoutBitBound.bridges A.D).map _=_
    unfold LayoutBitBound.bridges
    rw [List.map_ofFn]; apply congrArg List.ofFn;funext e;exact bridge_value A b e
  change (DecoderProgram.Block.mk (((shape A).1.map (fun v=>rowData.val (z,v))).map Prod.fst) ((shape A).2.map (fun p=>bridgeData.val (z,p))),
    ((shape A).1.map (fun v=>rowData.val (z,v))).map Prod.snd)=_
  rw [eq,List.map_ofFn,List.map_ofFn,br]
  unfold blockOf
  simp [←List.ofFn_eq_map,Function.comp_def]

theorem exact_program (cap : ℕ) :
    program.val ((shape A,GeomTable.sites raw cap),List.ofFn (config (raw:=raw) (cap:=cap)))=
      (dictionary A (List.finRange (GeomTable.table cap).length),marks A cap) := by
  let out:=fun k : Config=>oneBlock.val ((k,GeomTable.sites raw cap),shape A)
  have h : (List.ofFn (config (raw:=raw) (cap:=cap))).map out =
      List.ofFn (fun b : Block cap=>(blockOf raw A.D A.contacts (numeric A b),List.ofFn (record A b))) := by
    rw [List.map_ofFn]; apply congrArg List.ofFn;funext b;exact block_value A b
  change (((List.ofFn _).map out).map Prod.fst,(((List.ofFn _).map out).map Prod.snd).flatten)=_
  rw [h,List.map_ofFn,List.map_ofFn]
  simp [dictionary,marks,←List.ofFn_eq_map,List.map_ofFn,Function.comp_def,List.flatMap_def]

end MostLikelyDelaunay.RepeatedDictExact
