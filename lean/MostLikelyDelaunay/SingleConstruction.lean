-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.SingleAssembly
import MostLikelyDelaunay.InputGraph

namespace MostLikelyDelaunay.SingleConstruction
open GridCurves GridEdgeListProducer GridSparseLabels GridSparseLabelBits GridSparseTableBits
open GridSparsePipeline GridDiskPacked PlaneEmbeddingForest BitGridInputEmbedding
open PlaneLayoutGrid PlaneLayoutDrawing OrthogonalVisibility RoutingInput CellRealization

attribute [local irreducible] DrawingToCells.CompletionInput CompletionTheorem.Specification PlaneLayoutFromGrid.run

def Degree (raw : List Arc) := ∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3
def Simple (raw : List Arc) := (raw++raw.map Prod.swap).Nodup
def Planar (raw : List Arc) := ∀ v∈roots (encoded raw),Spherical (encoded raw) v

def baseSites (raw : List Arc) (t u : ℚ) := ((GridSparseEndToEnd.construct raw t u).val.map Result.sites).getD []
def baseCentres (raw : List Arc) (t u : ℚ) := ((GridSparseEndToEnd.construct raw t u).val.map Result.cells).getD []

theorem same_layout {raw : List Arc} {out : Output (encoded raw)}
    (done : compute (encoded raw)=some out) {t u : ℚ} {r : Result}
    (degree : Degree raw) (simple : Simple raw) (planar : Planar raw)
    (exec : (GridSparseEndToEnd.construct raw t u).val=some r) :
    let D := bars (drawing out.grid)
    Represents D (encoded raw).get ∧ GridCellContactModel.Contacts D ∧
      r.sites=allSites (records D t u) ∧ r.cells=(VisibilityOutline.centres D).map centre := by
  let es := encoded raw
  let n := (names raw).length
  let ps := List.ofFn fun i => (out.grid.x i,out.grid.y i)
  let x := PlaneLayoutGridTables.input out.grid
  let c := PlaneLayoutFromGrid.run n es.length x t u
  have deg := input_degree raw degree
  have ok := GridDiskDenseBitTime.from_edges es deg (input_simple raw simple) planar
  have draw : (GridDiskDenseBitTime.run es).val=some ps := ok.1.trans (positions_exact done)
  have ans : (finish (names raw) ps (rawLabels es) t u).val=some r := by
    exact (result_from_positions (fun _ xs => GridDiskDenseBitTime.run xs) raw t u draw).symm.trans exec
  have dataOK : (data ps (rawLabels es)).val=x := data_exact out
  have safety := (GridDrawingCheckBits.recognizes out.grid).2 out.planar
  change GridDrawingCheckBits.program.val x=true at safety
  have length : (rawLabels es).length=es.length := by simp [rawLabels]
  have row : (⟨(restore (names raw) ps).val,x,c.val.1,c.val.2,CompletionTheorem.output c.val.1 c.val.2⟩ : Result)=r := by
    apply Option.some.inj
    simpa only [finish,dataOK,safety,ite_true,length,n,c] using ans
  have model := GridCellContactModel.evaluated out.grid out.planar
    (out.labels ▸ (cubic_iff es).2 deg) t u
  let D := bars (drawing out.grid)
  obtain ⟨rep,_,contacts,value⟩ := model
  refine ⟨out.labels ▸ rep,contacts,?_,?_⟩
  · have h : c.val.1=r.sites := congrArg Result.sites row
    exact h.symm.trans (congrArg Prod.fst value)
  · have h : c.val.2=r.cells := congrArg Result.cells row
    exact h.symm.trans (congrArg Prod.snd value)

theorem common {raw : List Arc} (degree : Degree raw) (simple : Simple raw) (planar : Planar raw) :
    ∃ D : Bars (names raw).length (encoded raw).length,
      Represents D (encoded raw).get ∧ GridCellContactModel.Contacts D ∧
      ConstantDecoding.Incidence (GridForest.graph (encoded raw)) D.low D.high ∧
      ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
        baseSites raw t u=allSites (records D t u) ∧
        baseCentres raw t u=(VisibilityOutline.centres D).map centre ∧
        DrawingToCells.CompletionInput (baseSites raw t u) (baseCentres raw t u) := by
  obtain ⟨_,_,work⟩:=GridSparseEndToEnd.contact_layout_and_completion
  have q : 0<(1/8:ℚ) ∧ (1/8:ℚ)<1/4 := by norm_num
  obtain ⟨_,_,⟨out,done,_⟩,_⟩:=work raw q q degree simple planar
  let D:=bars (drawing out.grid)
  have base:=GridCellContactModel.evaluated out.grid out.planar
    (out.labels ▸ (cubic_iff _).2 (input_degree raw degree)) (1/8) (1/8)
  have rep : Represents D (encoded raw).get := out.labels ▸ base.1
  refine ⟨D,rep,base.2.2.1,InputGraph.incidence _ D rep (input_simple _ simple)
    ((cubic_iff _).2 (input_degree _ degree)),?_⟩
  intro t u ht hu
  obtain ⟨r,run,⟨_,_,_,_,_,_,_,ready,_⟩,_⟩:=work raw ht hu degree simple planar
  have h:=same_layout done degree simple planar run
  simpa only [baseSites,baseCentres,run,Option.map_some,Option.getD_some] using
    (show r.sites=allSites (records D t u) ∧ r.cells=(VisibilityOutline.centres D).map centre ∧
        DrawingToCells.CompletionInput r.sites r.cells from ⟨h.2.2.1,h.2.2.2,ready⟩)

end MostLikelyDelaunay.SingleConstruction
