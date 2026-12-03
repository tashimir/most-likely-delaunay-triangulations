-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCellContactModel
import MostLikelyDelaunay.GridSparseEndToEnd

namespace MostLikelyDelaunay.GridRawContactGeometry
open GridCurves GridEdgeListProducer GridSparseLabels GridSparseLabelBits GridSparseTableBits
open GridSparsePipeline GridDiskPacked PlaneEmbeddingForest BitGridInputEmbedding
open PlaneLayoutGrid PlaneLayoutDrawing OrthogonalVisibility RoutingInput CellRealization

attribute [local irreducible] DrawingToCells.CompletionInput CompletionTheorem.Specification PlaneLayoutFromGrid.run

def Realizes (raw : List Arc) (t u : ℚ) (r : Result) : Prop :=
  ∃ D : Bars (names raw).length (encoded raw).length,
    Represents D (encoded raw).get ∧ GridCellContactModel.Contacts D ∧
    r.sites=allSites (records D t u) ∧ r.cells=(VisibilityOutline.centres D).map centre

theorem Realizes.output {raw t u r} (h : Realizes raw t u r) :
    r.cells.Nodup ∧ ∀ p∈r.cells,∃ z : CellRealization.Grid, p=(2*(z.1:ℚ),2*(z.2:ℚ)) := by
  obtain ⟨D,_,H,_,eq⟩ := h
  rw [eq]
  refine ⟨H.distinct.map centre_inj,fun p hp => ?_⟩
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨z,rfl⟩

theorem geometry {raw : List Arc} {t u : ℚ} {r : Result}
    (degree : ∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3)
    (simple : (raw++raw.map Prod.swap).Nodup)
    (planar : ∀ v∈roots (encoded raw),Spherical (encoded raw) v)
    (exec : (GridSparseEndToEnd.construct raw t u).val=some r) (cert : Certified raw r) :
    Realizes raw t u r := by
  obtain ⟨out,done,_⟩ := cert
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
  refine ⟨D,out.labels ▸ rep,contacts,?_,?_⟩
  · have h : c.val.1=r.sites := congrArg Result.sites row
    exact h.symm.trans (congrArg Prod.fst value)
  · have h : c.val.2=r.cells := congrArg Result.cells row
    exact h.symm.trans (congrArg Prod.snd value)

theorem contact_layout :
    ∃ C k : ℕ, ∀ raw : List Arc, ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup → (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
      ∃ r, (GridSparseEndToEnd.construct raw t u).val=some r ∧ Certified raw r ∧ Realizes raw t u r ∧
        r.cells.length≤96643*((names raw).length+1)^3 ∧
        (GridSparseEndToEnd.construct raw t u).cost≤C*(inputSize raw t u+1)^k := by
  obtain ⟨C,k,works⟩ := GridSparseEndToEnd.contact_layout_and_completion
  refine ⟨C,k,fun raw {t u} ht hu deg simple planar => ?_⟩
  obtain ⟨r,exec,cert,cost⟩ := works raw ht hu deg simple planar
  obtain ⟨out,done,back,table,lookup,layout,check,ready,spec,ends,card,width⟩ := cert
  have original : Certified raw r := ⟨out,done,back,table,lookup,layout,check,ready,spec,ends,card,width⟩
  exact ⟨r,exec,original,geometry deg simple planar exec original,card,cost⟩

def circles (raw : List Arc) := GridSparseEndToEnd.construct raw (1/8) (1/8)

theorem edge_list_only :
    ∃ C k : ℕ, ∀ raw : List Arc,
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup → (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
      ∃ r, (circles raw).val=some r ∧ Realizes raw (1/8) (1/8) r ∧ r.cells.Nodup ∧
        (∀ p∈r.cells,∃ z : Grid,p=(2*(z.1:ℚ),2*(z.2:ℚ))) ∧
        r.cells.length≤96643*((names raw).length+1)^3 ∧
        (circles raw).cost≤C*(inputBits raw+1)^k := by
  obtain ⟨C,k,works⟩ := contact_layout
  let s := (1/8:ℚ)
  let W := 2*FaceCost.width s+12
  refine ⟨C*W^k,k,fun raw deg simple planar => ?_⟩
  have good : 0<s ∧ s<1/4 := by norm_num [s]
  obtain ⟨r,done,_,model,count,time⟩ := works raw good good deg simple planar
  have cap : inputSize raw s s+1≤W*(inputBits raw+1) := by
    dsimp only [inputSize,W]; nlinarith only [Nat.zero_le (FaceCost.width s*inputBits raw),Nat.zero_le (inputBits raw)]
  refine ⟨r,done,model,model.output.1,model.output.2,count,?_⟩
  apply time.trans
  calc
    C*(inputSize raw s s+1)^k ≤ C*(W*(inputBits raw+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap k)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]

end MostLikelyDelaunay.GridRawContactGeometry
