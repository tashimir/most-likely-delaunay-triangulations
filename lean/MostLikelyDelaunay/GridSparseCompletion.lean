-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridSparseCubicDrawing
import MostLikelyDelaunay.GridSparseLabelBits
import MostLikelyDelaunay.GridEdgeListTableCost

namespace MostLikelyDelaunay.GridSparseLabels
open PlaneEmbeddingForest PlaneLayoutGrid GridEdgeListProducer BitGridInputEmbedding GridDiskPacked

private theorem indexed_count (es : List (Port n)) (f : Port n → Fin n) (v : Fin n) :
    (VisibilityOutline.ends (fun e => f (es.get e)) v).length =
      (es.filter (fun e => decide (f e=v))).length := by
  have names : (List.finRange es.length).map es.get=es := by rw [←List.ofFn_eq_map,List.ofFn_get]
  have counts := congrArg (fun z : List (Port n) => (z.filter (fun e => decide (f e=v))).length) names
  simpa only [VisibilityOutline.ends,List.filter_map,List.length_map,Function.comp_def] using counts

theorem cubic_iff (es : List (Port n)) :
    RoutingInput.Cubic es.get ↔ ∀ v,(atVertex es v).length=3 := by
  have eq (v : Fin n) : (VisibilityOutline.ends (fun e => (es.get e).1) v).length+
      (VisibilityOutline.ends (fun e => (es.get e).2) v).length=(atVertex es v).length := by
    rw [indexed_count es Prod.fst v,indexed_count es Prod.snd v]
    simp only [atVertex,darts,List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def]
    have cv (x y : Fin n) : decide (x=y)=(x==y) := by
      by_cases h : x=y <;> simp [h]
    simp only [cv]
    rfl
  exact ⟨fun deg v => (eq v).symm.trans (deg v),fun degree v => (eq v).trans (degree v)⟩

private theorem raw_length_bits (raw : List Arc) : raw.length≤GridSparseLabelBits.inputBits raw := by
  induction raw with
  | nil => simp
  | cons p ps ih =>
    change ps.length+1≤(p.1.bits.length+1+(p.2.bits.length+1+GridSparseLabelBits.volume (GridSparseLabelBits.fields ps)))+1
    change ps.length≤GridSparseLabelBits.volume (GridSparseLabelBits.fields ps)+1 at ih
    omega

theorem raw_cells (t u : ℚ) (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) :
    ∃ C k : ℕ, ∀ raw : List Arc,
      (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
      (raw++raw.map Prod.swap).Nodup →
      (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
      ∃ out : Output (encoded raw), compute (encoded raw)=some out ∧
        let data := PlaneLayoutGridTables.input out.grid
        let r := PlaneLayoutFromGrid.run (names raw).length (encoded raw).length data t u
        GridDrawingCheckBits.program.val data=true ∧ DrawingToCells.CompletionInput r.val.1 r.val.2 ∧
        CompletionTheorem.Specification r.val.1 r.val.2 ∧ r.val.2.length≤96643*((names raw).length+1)^3 ∧
        (GridSparseLabelBits.compress raw).cost+GridDrawingCheckBits.program.cost data+r.cost+
          CompletionTheorem.bitTime r.val.1 r.val.2 ≤ C*(GridSparseLabelBits.inputBits raw+1)^k := by
  obtain ⟨A,k,time⟩ := checked_cell_time t u ht hu
  refine ⟨50+A,3+k,?_⟩
  intro raw cubic simple planar
  have degree := input_degree raw cubic
  obtain ⟨out,done⟩ := total (encoded raw) degree (input_simple raw simple) planar
  obtain ⟨check,ready,spec,size,bound⟩ := time _ out done ((cubic_iff _).2 degree)
  refine ⟨out,done,check,ready,spec,size,?_⟩
  let B := GridSparseLabelBits.inputBits raw+1
  have fit : (encoded raw).length+1≤B := by
    have len : (encoded raw).length=raw.length := by simp [encoded]
    have h := raw_length_bits raw
    dsimp [B]; omega
  have pos : 1≤B := Nat.succ_pos _
  have first := (GridSparseLabelBits.compressed raw).2
  have cc := first.trans (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_right pos (by omega : 3≤3+k)))
  have coords := bound.trans (Nat.mul_le_mul_left A ((Nat.pow_le_pow_left fit k).trans
    (Nat.pow_le_pow_right pos (by omega : k≤3+k))))
  simpa only [Nat.add_assoc,Nat.add_mul] using Nat.add_le_add cc coords

end MostLikelyDelaunay.GridSparseLabels
