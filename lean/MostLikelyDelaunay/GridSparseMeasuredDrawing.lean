-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridSparsePipeline

namespace MostLikelyDelaunay.GridSparsePipeline
open GridEdgeListProducer GridSparseLabels GridSparseLabelBits GridSparseTableBits BitArithmeticWords
open GridCurves PlaneEmbeddingForest PlaneLayoutGrid FaceCost BitGridInputEmbedding GridDiskPacked

set_option maxHeartbeats 400000
attribute [local irreducible] DrawingToCells.CompletionInput CompletionTheorem.Specification PlaneLayoutFromGrid.run

def Certified (raw : List Arc) (r : Result) : Prop :=
  ∃ out : Output (encoded raw), compute (encoded raw)=some out ∧
    (encoded raw).map (decode raw)=raw ∧
    r.table=List.ofFn (fun i => ((names raw).get i,out.grid.x i,out.grid.y i)) ∧
    (∀ i, r.table.lookup ((names raw).get i)=some (out.grid.x i,out.grid.y i)) ∧
    r.layout=PlaneLayoutGridTables.input out.grid ∧ GridDrawingCheckBits.program.val r.layout=true ∧
    DrawingToCells.CompletionInput r.sites r.cells ∧ CompletionTheorem.Specification r.sites r.cells ∧
    r.completion=CompletionTheorem.output r.sites r.cells ∧ r.cells.length≤96643*((names raw).length+1)^3 ∧
    ∀ i,out.grid.x i<2^(30*raw.length+4) ∧ out.grid.y i<2^(30*raw.length+4)

theorem result_from_positions (draw : Drawer) (raw : List Arc) (t u : ℚ) {ps : List Coord}
    (h : (draw (names raw).length (encoded raw)).val=some ps) :
    (run draw raw t u).val=(finish (names raw) ps (rawLabels (encoded raw)) t u).val := by
  have d : run draw raw t u=dispatch draw (names raw) (rawLabels (encoded raw)) (compress raw).cost t u :=
    congrArg (fun z : List ℕ × List Arc => dispatch draw z.1 z.2 (compress raw).cost t u) (compressed raw).1
  simp only [d,dispatch,(validate_rows (encoded raw)).1,h]

theorem combine (draw : Drawer) (d : P)
    (works : ∀ {n} (es : List (Port n)), (∀ v,(atVertex es v).length=3) → (darts es).Nodup →
      (∀ v∈roots es,Spherical es v) → (draw n es).val=positions es ∧ (draw n es).cost≤d.atN es.length) :
    ∃ C k : ℕ, ∀ raw : List Arc, ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup → (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
      ∃ r, (run draw raw t u).val=some r ∧ Certified raw r ∧
        (run draw raw t u).cost≤C*(inputSize raw t u+1)^k := by
  obtain ⟨A,l,next⟩ := finish_spec
  let b : P := .plus .var (.k 1)
  let p : P := .plus (.times (.k 600) (powP b 3)) (.plus d (.times (.k A) (powP b l)))
  obtain ⟨C,k,cap⟩ := p.power
  refine ⟨C,k,fun raw {t u} ht hu cubic simple planar => ?_⟩
  let es := encoded raw
  let n := (names raw).length
  let N := inputSize raw t u
  have degree := input_degree raw cubic
  have unrep := input_simple raw simple
  obtain ⟨out,done⟩ := total es degree unrep planar
  obtain ⟨chart,work⟩ := works es degree unrep planar
  let ps := List.ofFn (fun i => (out.grid.x i,out.grid.y i))
  have drawOK : (draw n es).val=some ps := chart.trans (positions_exact done)
  obtain ⟨r,fr,tab,layout,ready,spec,endpoints,count,time⟩ :=
    next raw out done ((cubic_iff _).2 degree) ht hu
  have cc := compressed raw
  have decoded : run draw raw t u=dispatch draw (names raw) (rawLabels es) (compress raw).cost t u :=
    congrArg (fun z : List ℕ × List Arc => dispatch draw z.1 z.2 (compress raw).cost t u) cc.1
  have vr := validate_rows es
  have exactRun : (run draw raw t u).val=some r := by
    exact (result_from_positions draw raw t u drawOK).trans fr
  refine ⟨r,exactRun,?_,?_⟩
  · obtain ⟨table,valid,_,_,read,_,_,_,narrow⟩ := coordinates done
    have doneRaw : compute (encoded raw)=some out := done
    have same : table=r.table := by
      rw [tab]
      unfold fromLabelledEdges at valid
      simpa [doneRaw] using valid.symm
    exact ⟨out,done,restores _,tab,same ▸ read,layout,
      layout ▸ (GridDrawingCheckBits.recognizes out.grid).2 out.planar,
      ready,spec,endpoints,count,narrow⟩
  · have formula : (run draw raw t u).cost = (compress raw).cost+(validate n (rawLabels es)).cost+
        10*(n+(rawLabels es).length+1)^2+(draw n es).cost+
          (finish (names raw) ps (rawLabels es) t u).cost+4 := by
      simp only [decoded,dispatch,vr.1,drawOK,n]
    rw [formula]
    obtain ⟨eb,nb,len⟩ := input_fits raw
    have m : es.length≤N := by dsimp only [N,inputSize,es]; omega
    have v : n≤2*N := by dsimp only [N,inputSize,n]; omega
    have comp := cc.2.trans (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left
      (show inputBits raw+1≤N+1 by dsimp only [N,inputSize]; omega) 3))
    have valid := vr.2.trans (Nat.add_le_add_right (Nat.mul_le_mul m
      (Nat.mul_le_mul_left 24 (show n+1≤2*N+1 by omega))) 1)
    have loc := work.trans (d.monotone m)
    have rows : (rawLabels es).length=es.length := by simp [rawLabels]
    have scan := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (show n+(rawLabels es).length+1≤3*N+1 by omega) 2)
    change (finish (names raw) ps (rawLabels es) t u).cost≤A*(N+1)^l at time
    apply le_trans _ (cap N)
    simp only [p,b,P.atN,powP_at]
    have W : N≤(N+1)^2 := by nlinarith only [Nat.zero_le (N*N)]
    have W' : 1≤(N+1)^3 := Nat.one_le_pow _ _ (by omega)
    change (validate n (rawLabels es)).cost≤N*(24*(2*N+1))+1 at valid
    nlinarith only [comp,valid,loc,scan,time,Nat.zero_le (N*N*N),Nat.zero_le (N*N),Nat.zero_le N,W,W']

end MostLikelyDelaunay.GridSparsePipeline
