-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskRootKeys
import MostLikelyDelaunay.GridRecoveredInputDisk
import MostLikelyDelaunay.GridSparseLabels

namespace MostLikelyDelaunay.GridDiskPacked
open GridForest GridEdgeListProducer PlaneEmbeddingForest GridDiskStars BitGridInputEmbedding
open PlaneLayoutGrid

theorem total (es : List (Port n)) (degree : ∀ u,(atVertex es u).length=3)
    (simple : (darts es).Nodup) (planar : ∀ v∈roots es,Spherical es v) :
    ∃ out : GridEdgeListProducer.Output es,compute es=some out := by
  classical
  have existsLocal (i : Fin (roots es).length) :
      ∃ D : LocalDisk n,GridEdgeListProducer.rotation es ((roots es).get i)=some D.rs ∧
        (∀ v : Fin n,v.val∈D.active ↔ owner es v=i) ∧
        ∀ e∈es,owner es e.1=i → graph D.mesh.edges e.1.val e.2.val := by
    obtain ⟨rs,computed,d,first,K,disc,active,incident⟩ :=
      GridRecoveredInputDisk.input_disk_original es ((roots es).get i) degree simple (planar _ ((roots es).get_mem i))
    let D : LocalDisk n := ⟨rs,d,(collar n rs d).1,(collar n rs d).2.1,(collar n rs d).2.2,
      K,first,rfl,disc⟩
    exact ⟨D,computed,fun v => (active v).trans (by_component es v i),
      fun e he h => incident e he ((by_component es e.1 i).2 h)⟩
  choose D rot partition inc using existsLocal
  obtain ⟨loops,edgeSimple⟩ := simple_edges es simple
  exact compute_of_disks es D rot (owner es) partition (edge_owner es)
    (fun e => inc (owner es (es.get e).1) (es.get e) (es.get_mem e) rfl) loops edgeSimple

theorem sparse_total (raw : List Arc)
    (degree : ∀ u,(atVertex (GridSparseLabels.encoded raw) u).length=3)
    (simple : (darts (GridSparseLabels.encoded raw)).Nodup)
    (planar : ∀ v∈roots (GridSparseLabels.encoded raw),Spherical (GridSparseLabels.encoded raw) v) :
    ∃ (rows : List (ℕ×Coord)) (P : GridInput (GridSparseLabels.names raw).length (GridSparseLabels.encoded raw).length),
      GridSparseLabels.fromLabelledEdges raw=some rows ∧ P.g=(GridSparseLabels.encoded raw).get ∧
      (GridSparseLabels.encoded raw).map (GridSparseLabels.decode raw)=raw ∧ meetsOnlyAtEnds P ∧
      rows=List.ofFn (fun i => ((GridSparseLabels.names raw).get i,P.x i,P.y i)) ∧
      ∀ i,P.x i<2^(30*raw.length+4) ∧ P.y i<2^(30*raw.length+4) := by
  obtain ⟨out,run⟩ := total _ degree simple planar
  let rows := List.ofFn (fun i => ((GridSparseLabels.names raw).get i,out.grid.x i,out.grid.y i))
  have done : GridSparseLabels.fromLabelledEdges raw=some rows := by simp [GridSparseLabels.fromLabelledEdges,run,rows]
  obtain ⟨P,g,back,plane,ids,bits⟩ := GridSparseLabels.certified done
  exact ⟨rows,P,done,g,back,plane,ids,bits⟩

end MostLikelyDelaunay.GridDiskPacked
