-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarInitialState
import MostLikelyDelaunay.GridRecoveredNumericRotation
import MostLikelyDelaunay.GridRecoveredOuterSeed

namespace MostLikelyDelaunay.GridRecoveredInputDisk

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn GridRecoveredLabels GridRecoveredFaceIndex
  GridTriangularCollar GridRecoveredMap GridCollarMesh GridDiskStars GridDiskFan GridDiskPeel
  GridCollarRing GridCollarRelabel BitGridInputEmbedding

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

noncomputable section
local instance facesFinite : Fintype (Classes (forward degree simple hp x)) := Fintype.ofFinite _
local instance fDec : DecidableEq (Classes (forward degree simple hp x)) := Classical.decEq _
private noncomputable abbrev m := mapData degree simple hp x
private abbrev A := Node (Vertex es v) (Dart es v) (Classes (forward degree simple hp x))

theorem at_seed (d : Dart es v) (K : Mesh (A degree simple hp x))
    (allV : K.vertices=Finset.univ) (allE : K.edges=GridCollarCells.edges (m degree simple hp x))
    (allF : K.faces=(GridCollarCells.triangles (m degree simple hp x)).erase
      (GridCollarCells.triangle (m degree simple hp x) (d,0))) :
    let s := encode d
    let built := collar n (output x P) s
    ∃ L : Mesh ℕ, Disk s.1 s.2 built.2.1 built.1 [s.1,built.2.2,s.2] L ∧
      (∀ w : Fin n,w.val∈built.1 ↔ key es w=key es v) ∧
      (∀ e∈es,key es e.1=key es v → graph L.edges e.1.val e.2.val) := by
  let M := m degree simple hp x
  let g : A degree simple hp x ↪ ℕ := ⟨label degree simple hp x,unique_labels degree simple hp x⟩
  let K' := rename g K
  let T := GridCollarCells.triangles M
  let f := GridCollarCells.triangle M (d,0)
  let a := (encode d).1
  let b := (encode d).2
  let c := (collar n (output x P) (encode d)).2.2
  let active := GridRecoveredLabels.active n (output x P)
  let R := (collar n (output x P) (encode d)).2.1
  have present (j : ℕ) : j∈active ↔ j∈K'.vertices := by
    change j∈GridRecoveredLabels.active _ _ ↔ j∈K.vertices.map g
    rw [present_iff degree simple hp x,allV,Finset.mem_map]
    simp only [Finset.mem_univ,true_and]
    rfl
  have name (u : A degree simple hp x) : g u∈active := (present_iff degree simple hp x _).2 ⟨u,rfl⟩
  have tri : ({a,c,b}:Finset ℕ)=f.map g := by
    have h := GridRecoveredOuterSeed.outer_triangle degree simple hp x d
    simpa [a,b,c,f,M,g,Finset.map_eq_image] using h
  have face : f∈T := Finset.mem_image.mpr ⟨(d,0),Finset.mem_univ _,rfl⟩
  have ac : a≠c := fun eq => (show (Node.old (tail d):A degree simple hp x)≠.corner d by simp) (g.injective eq)
  have cb : c≠b := fun eq => (show (Node.corner d:A degree simple hp x)≠.old (tail (twin d)) by simp) (g.injective eq)
  have ab : a≠b := fun eq => no_loops simple d (Node.old.inj (g.injective (show g (.old (tail d))=g (.old (tail (twin d))) from eq)))
  have originalLabels (w : Fin n) : w.val∈active ↔ key es w=key es v := by
    rw [show active=GridRecoveredLabels.active _ _ from rfl,present_iff degree simple hp x]
    constructor
    · rintro ⟨u,h⟩
      cases u with
      | old z =>
        have hit : z.val=w := Fin.ext h
        exact hit ▸ (Finset.mem_filter.mp z.property).2
      | corner q =>
        change n+_=w.val at h
        have := w.isLt
        omega
      | hub q =>
        change n+_+_=w.val at h
        have := w.isLt
        omega
    · intro h
      exact ⟨Node.old ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
  have originalEdges (e : Port n) (he : e∈es) (same : key es e.1=key es v) :
      graph K'.edges e.1.val e.2.val := by
    let q : Dart es v := ⟨e,List.mem_append_left _ he,same⟩
    change graph (cells g K.edges) (g (start M (q,.ab))) (g (tip M (q,.ab)))
    rw [pair,allE]
    exact adjacent M (q,.ab)
  refine ⟨K',?_,originalLabels,originalEdges⟩
  refine GridCollarInitialState.triangle_disk K' (cells g T) R active a c b ac ab cb
    (GridRecoveredActive.distinct degree simple hp x) present ?_ ?_ ?_ ?_ ?_
  · intro u mem
    rw [tri] at mem
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp mem
    exact name _
  · rw [tri]
    exact (Finset.mem_map' (Finset.mapEmbedding g).toEmbedding).2 face
  · change cells g K.faces=_
    rw [allF,tri]
    exact Finset.map_erase _ _ _
  · intro i hi j hj ne
    rw [tri] at hi hj
    obtain ⟨i,mi,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,mj,rfl⟩ := Finset.mem_map.mp hj
    apply (pair g _ _ _).2
    rw [allE]
    exact triangle_closed M mi mj (fun eq => ne (congrArg g eq))
  · intro j hj
    obtain ⟨u,rfl⟩ := (present_iff degree simple hp x j).1 hj
    obtain ⟨p,rfl,row⟩ := GridRecoveredNumericRotation.full_star degree simple hp x (encode d) u
    obtain ⟨ns,e,nd,edge,ring⟩ := cyclic_star_at M (simple_dart (es:=es) (v:=v))
      (collar_vertex_orbit degree simple hp x) p
    have exactRow : R (g (start M p))=ns.map g := by
      rw [e,rotationList,List.map_ofFn]
      exact row
    change (R (g (start M p))).Nodup ∧ 3≤(R (g (start M p))).length ∧
      (∀ j,j∈R (g (start M p)) ↔ graph K'.edges (g (start M p)) j) ∧
      Interior (triangles (cells g T)) (g (start M p)) (R (g (start M p)))
    rw [exactRow]
    refine ⟨nd.map g.injective,by simpa using degree_three M (simple_dart (es:=es) (v:=v)) p edge,
      ?_,inner_map g ring⟩
    intro j
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      apply (pair g _ _ _).2
      rw [allE]
      exact (edge _).1 hz
    · intro h
      have mem : j∈active := (present _).2 (K'.edgeVerts _ h (by simp))
      obtain ⟨z,rfl⟩ := (present_iff degree simple hp x j).1 mem
      apply List.mem_map.mpr
      refine ⟨z,(edge _).2 ?_,rfl⟩
      rw [←allE]
      exact (pair g _ _ _).1 h

theorem input_disk_original (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ rs, GridEdgeListProducer.rotation es v=some rs ∧ ∃ s : Arc, (arcRows rs).head?=some s ∧
      ∃ K : Mesh ℕ, Disk s.1 s.2 (collar n rs s).2.1 (collar n rs s).1 [s.1,(collar n rs s).2.2,s.2] K ∧
        (∀ w : Fin n,w.val∈(collar n rs s).1 ↔ key es w=key es v) ∧
        (∀ e∈es,key es e.1=key es v → graph K.edges e.1.val e.2.val) := by
  obtain ⟨P,x,rows,hp,meshes⟩ := GridRecoveredDisk.recovered_disk es v degree simple planar
  obtain ⟨d,first⟩ := GridRecoveredOuterSeed.first degree hp x
  obtain ⟨K,hv,he,hf⟩ := meshes (d,0)
  exact ⟨_,rows,_,first,at_seed degree simple hp x d K hv he hf⟩

theorem input_disk (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ rs, GridEdgeListProducer.rotation es v=some rs ∧ ∃ s : Arc, (arcRows rs).head?=some s ∧
      ∃ K : Mesh ℕ, Disk s.1 s.2 (collar n rs s).2.1 (collar n rs s).1 [s.1,(collar n rs s).2.2,s.2] K := by
  obtain ⟨rs,rows,s,first,K,disk,_⟩ := input_disk_original es v degree simple planar
  exact ⟨rs,rows,s,first,K,disk⟩

end
end MostLikelyDelaunay.GridRecoveredInputDisk
