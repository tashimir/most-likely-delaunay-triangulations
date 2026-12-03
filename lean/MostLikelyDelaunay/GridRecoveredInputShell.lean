-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.GridRecoveredInputDisk
import MostLikelyDelaunay.GridDiskNoCross

namespace MostLikelyDelaunay.GridRecoveredInputDisk

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts
  PlaneEmbeddingXor PlaneEmbeddingProducer PlaneEmbeddingRotationRows GridDiskPeel GridDiskStars
  GridContourPeeling BitGridInputEmbedding

theorem active_bound {n : ℕ} (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (planar : Spherical es v)
    (rs : Rotation) (actual : GridEdgeListProducer.rotation es v=some rs) (s : Arc) :
    (collar n rs s).1.length ≤ 7*(localVertices es v).card := by
  obtain ⟨P,x,_,hp,hrows,_,_⟩ := GridRecoveredMap.recovered_map es v degree simple planar
  obtain rfl : rs=output x P := Option.some.inj (actual.symm.trans hrows)
  rw [GridRecoveredLabels.collar_active]
  simpa only [original_vertices es v P hp] using GridRecoveredActive.length_bound degree hp x

theorem input_shell {n : ℕ} (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ rs, GridEdgeListProducer.rotation es v=some rs ∧ ∃ s : Arc, (arcRows rs).head?=some s ∧
      let c := collar n rs s
      ∃ out : Certified s.1 s.2 [s.1,c.2.2,s.2],
        peel s.1 s.2 c.2.1 c.1.length c.1 [s.1,c.2.2,s.2]=some out ∧ out.seen.Perm c.1 ∧
        out.seen.length≤7*(localVertices es v).card ∧
        (∀ w : Fin n,w.val∈out.seen ↔ key es w=key es v) ∧
        (∀ e∈es,key es e.1=key es v →
          (e.1.val,e.2.val)∈out.edges ∨ (e.2.val,e.1.val)∈out.edges) := by
  obtain ⟨rs,actual,s,first,K,D,labels,edges⟩ := input_disk_original es v degree simple planar
  obtain ⟨out,success,all,rep⟩ := D.peels
  refine ⟨rs,actual,s,first,out,success,all,?_,?_,?_⟩
  · rw [all.length_eq]
    exact active_bound es v degree simple planar rs actual s
  · exact fun w => all.mem_iff.trans (labels w)
  · exact fun e mem whereAt => (rep ..).1 (edges e mem whereAt)

end MostLikelyDelaunay.GridRecoveredInputDisk
