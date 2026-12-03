-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridSparseGridOnly
import MostLikelyDelaunay.GridRealSegments

namespace MostLikelyDelaunay.ContactLayoutFromEdges
open GridEdgeListProducer GridSparseLabels BitGridInputEmbedding PlaneLayoutGrid GridDiskPacked

def RealPlanar (g : GridInput n m) : Prop :=
  ∀ i j : Fin m, i≠j → ∀ s t : ℝ, 0≤s → s≤1 → 0≤t → t≤1 →
  GridRealSegments.point (GridDrawingCheck.pt g (g.g i).1) (GridDrawingCheck.pt g (g.g i).2) s =
    GridRealSegments.point (GridDrawingCheck.pt g (g.g j).1) (GridDrawingCheck.pt g (g.g j).2) t →
  (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

theorem grid : ∃ C k : ℕ, ∀ raw : List Arc,
    (∀ v∈names raw,((raw++raw.map Prod.swap).filter (fun e => e.1==v)).length=3) →
    (raw++raw.map Prod.swap).Nodup →
    (∀ v∈roots (encoded raw),Spherical (encoded raw) v) →
    ∃ (table : List (ℕ×Coord)) (g : GridInput (names raw).length (encoded raw).length),
      (GridSparseGridOnly.run raw).val=some table ∧
      (GridSparseGridOnly.run raw).cost≤C*(GridSparseLabelBits.inputBits raw+1)^k ∧
      (encoded raw).map (decode raw)=raw ∧ g.g=(encoded raw).get ∧
      table=List.ofFn (fun i => ((names raw).get i,g.x i,g.y i)) ∧
      meetsOnlyAtEnds g ∧ RealPlanar g ∧
      ∀ i,g.x i<2^(30*raw.length+4) ∧ g.y i<2^(30*raw.length+4) := by
  obtain ⟨C,k,works⟩:=GridSparseGridOnly.grid_only
  refine ⟨C,k,fun raw deg simple planar => ?_⟩
  obtain ⟨table,found,original,time⟩:=works raw deg simple planar
  obtain ⟨g,edges,namesOK,flat,coords,width⟩:=GridSparseLabels.certified original
  exact ⟨table,g,found,time,namesOK,edges,coords,flat,GridRealSegments.real_edges g flat,width⟩

end MostLikelyDelaunay.ContactLayoutFromEdges
