-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridSparsePipeline
import MostLikelyDelaunay.GridDiskDenseBitTime

namespace MostLikelyDelaunay.GridSparseGridOnly
open GridEdgeListProducer GridSparseLabelBits GridSparseLabels GridSparseTableBits GridSparsePipeline
  GridDiskPacked BitArithmeticWords PlaneEmbeddingForest FaceCost BitGridInputEmbedding

private def fromDictionary (d : List ℕ×List Arc) (cost : ℕ) : Meter (Option (List (ℕ×Coord))) :=
  let n:=d.1.length
  let b:=validate n d.2
  let pre:=cost+b.cost+10*(n+d.2.length+1)^2
  match b.val with
  | none => ⟨none,pre⟩
  | some es =>
    let draw:=GridDiskDenseBitTime.run es
    match draw.val with
    | none => ⟨none,pre+draw.cost+2⟩
    | some ps =>
      let table:=restore d.1 ps
      ⟨some table.val,pre+draw.cost+table.cost+4⟩

def run (raw : List Arc) : Meter (Option (List (ℕ×Coord))) :=
  let d:=compress raw
  fromDictionary d.val d.cost

theorem grid_only :
    ∃ C k : ℕ, ∀ raw : List Arc,
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup → (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
      ∃ rows, (run raw).val=some rows ∧ fromLabelledEdges raw=some rows ∧
        (run raw).cost≤C*(inputBits raw+1)^k := by
  let poly : P:=.plus GridDiskDenseBitTime.bound (.times (.k 4096) (powP (.plus .var (.k 1)) 3))
  obtain ⟨C,k,cap⟩:=poly.power
  refine ⟨C,k,fun raw cubic simple planar => ?_⟩
  let es:=encoded raw
  let n:=(names raw).length
  let N:=inputBits raw
  have degree:=input_degree raw cubic
  obtain ⟨out,done⟩:=total es degree (input_simple raw simple) planar
  obtain ⟨result,time⟩:=GridDiskDenseBitTime.from_edges es degree (input_simple raw simple) planar
  let ps:=List.ofFn (fun i => (out.grid.x i,out.grid.y i))
  let rows:=List.ofFn (fun i => ((names raw).get i,out.grid.x i,out.grid.y i))
  have draw : (GridDiskDenseBitTime.run es).val=some ps := result.trans (positions_exact done)
  have dict:=compressed raw
  have decoded : run raw=fromDictionary (names raw,rawLabels es) (compress raw).cost :=
    congrArg (fun d => fromDictionary d (compress raw).cost) dict.1
  have valRows:=validate_rows es
  have outcome : (restore (names raw) ps).val=rows := restore_names raw out
  refine ⟨rows,?_,?_,?_⟩
  · rw [decoded]
    simpa only [fromDictionary,valRows.1,draw] using congrArg some outcome
  · change (compute es).bind _=_
    rw [done];rfl
  · have fullCost : (run raw).cost=(compress raw).cost+(validate n (rawLabels es)).cost+
        10*(n+(rawLabels es).length+1)^2+(GridDiskDenseBitTime.run es).cost+(restore (names raw) ps).cost+4 := by
      simp only [decoded,fromDictionary,valRows.1,draw,n]
    obtain ⟨rawLen,nameLen,encLen⟩:=input_fits raw
    have el : es.length≤N := encLen ▸ rawLen
    have labels : n≤2*N := nameLen
    have rowsLen : (rawLabels es).length=es.length := by simp [rawLabels]
    have copies:=restore_time (names raw) ps 0
    have volume:=names_volume raw
    let x:=PlaneLayoutGridTables.input out.grid
    have dataOK : (data ps (rawLabels es)).val=x := data_exact out
    have left : width (records 0 ps).val≤width x := by
      rw [←dataOK]
      change _≤width (records 0 ps).val+width (records 0 (rawLabels es)).val+1
      omega
    have enc:=table_width _ out done ((cubic_iff _).2 degree)
    have wd : width x≤300*(N+1)^2+3 :=
      enc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left (Nat.succ_le_succ el) 2)) _)
    have copyBound : (restore (names raw) ps).cost≤N+6*(300*(N+1)^2+3) :=
      copies.trans (Nat.add_le_add volume (Nat.mul_le_mul_left 6 (left.trans wd)))
    have indices:=valRows.2.trans (Nat.add_le_add_right (Nat.mul_le_mul el
      (Nat.mul_le_mul_left 24 (Nat.succ_le_succ labels))) 1)
    have scan:=Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (show n+(rawLabels es).length+1≤3*N+1 by omega) 2)
    have layout:=time.trans (GridDiskDenseBitTime.bound.monotone el)
    have origin : (compress raw).cost≤50*(N+1)^3 := dict.2
    apply le_trans _ (cap N)
    rw [fullCost]
    change (validate n (rawLabels es)).cost≤N*(24*(2*N+1))+1 at indices
    simp only [poly,P.atN,powP_at]
    nlinarith only [origin,indices,scan,copyBound,layout,Nat.zero_le N,Nat.zero_le (N*N),Nat.zero_le (N*N*N)]

theorem labelled_grid :
    ∃ C k : ℕ, ∀ raw : List Arc,
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup → (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
      ∃ (rows : List (ℕ×Coord)) (P : PlaneLayoutGrid.GridInput (names raw).length (encoded raw).length),
        (run raw).val=some rows ∧ (run raw).cost≤C*(inputBits raw+1)^k ∧
        fromLabelledEdges raw=some rows ∧ rows.map Prod.fst=names raw ∧
        (∀ i : Fin (names raw).length,rows.lookup ((names raw).get i)=some (P.x i,P.y i)) ∧
        (encoded raw).map (decode raw)=raw ∧ P.g=(encoded raw).get ∧ PlaneLayoutGrid.meetsOnlyAtEnds P ∧
        ∀ i,P.x i<2^(30*raw.length+4) ∧ P.y i<2^(30*raw.length+4) := by
  obtain ⟨C,k,total⟩:=grid_only
  refine ⟨C,k,fun raw cubic simple planar => ?_⟩
  obtain ⟨rows,returned,agrees,clock⟩:=total raw cubic simple planar
  obtain ⟨table,P,accepted,keys,_,lookup,back,edge,plane,bits⟩:=cubic_drawing raw cubic simple planar
  obtain rfl : table=rows := Option.some.inj (accepted.symm.trans agrees)
  exact ⟨table,P,returned,clock,agrees,keys,lookup,back,edge,plane,bits⟩

end MostLikelyDelaunay.GridSparseGridOnly
