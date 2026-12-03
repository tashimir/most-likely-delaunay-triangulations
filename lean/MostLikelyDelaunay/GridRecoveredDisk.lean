-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarMesh

namespace MostLikelyDelaunay.GridRecoveredDisk

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingXor
  PlaneEmbeddingRotationRows PlaneEmbeddingProducer PlaneEmbeddingHandshake PlaneEmbeddingSplice
  BitGridInputEmbedding BitGridInputOrbitTransfer BitGridInputFirstReturn GridTriangularCollar
  GridRecoveredMap GridCollarMesh
open GridDiskStars (Mesh)

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n}
variable (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
    {P : Component n} (hp : (blocks es)[v]=some P) (r : Row (n+1))

theorem paths (a b : Vertex es v) :
    Relation.ReflTransGen (OldAdj (mapData degree simple hp r)) a b := by
  let M := mapData degree simple hp r
  have flip {x y : Vertex es v} (h : OldAdj M x y) : OldAdj M y x := by
    obtain ⟨d,rfl,rfl⟩ := h
    exact ⟨M.rev d,rfl,by rw [M.reverse_reverse]⟩
  have reversePath {x y : Vertex es v} (walk : Relation.ReflTransGen (OldAdj M) x y) :
      Relation.ReflTransGen (OldAdj M) y x := by
    induction walk with
    | refl => exact .refl
    | tail _ adj ih => exact (Relation.ReflTransGen.single (flip adj)).trans ih
  have lift {x y : Fin n} (p : Reach es x y) : ∀ hx : x∈localVertices es v,∀ hy : y∈localVertices es v,
      Relation.ReflTransGen (OldAdj M) ⟨x,hx⟩ ⟨y,hy⟩ := by
    induction p with
    | refl => exact fun _ _ => .refl
    | rel x y mem =>
      intro h k
      have here : key es x=key es v := (Finset.mem_filter.mp h).2
      let d : Dart es v := ⟨(x,y),List.mem_append_left _ mem,here⟩
      exact .single ⟨d,rfl,rfl⟩
    | symm _ _ _ ih => exact fun h k => reversePath (ih k h)
    | trans x y z p _ i j =>
      intro h k
      have eq : key es x=key es y := ((correct es).2.2 ..).2 p
      have hy : y∈localVertices es v := Finset.mem_filter.mpr ⟨Finset.mem_univ y,eq.symm.trans (Finset.mem_filter.mp h).2⟩
      exact (i h hy).trans (j hy k)
  exact lift (((correct es).2.2 ..).1 ((Finset.mem_filter.mp a.property).2.trans (Finset.mem_filter.mp b.property).2.symm)) a.property b.property

theorem covers : Function.Surjective (mapData degree simple hp r).face := by
  rintro f
  obtain ⟨d,h⟩ := Quotient.exists_rep f
  exact ⟨d,h⟩

noncomputable section

local instance faceFintype : Fintype (Classes (forward degree simple hp r)) := Fintype.ofFinite _
local instance faceDec : DecidableEq (Classes (forward degree simple hp r)) := Classical.decEq _

theorem recovered_disk (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ P r, GridEdgeListProducer.rotation es v=some (output r P) ∧ ∃ hp : (blocks es)[v]=some P,
      ∀ outer : Dart es v × Fin 3, ∃ K : Mesh (Node (Vertex es v) (Dart es v) (Classes (forward degree simple hp r))),
        K.vertices=Finset.univ ∧ K.edges=GridCollarCells.edges (mapData degree simple hp r) ∧
        K.faces=(GridCollarCells.triangles (mapData degree simple hp r)).erase (GridCollarCells.triangle (mapData degree simple hp r) outer) := by
  obtain ⟨P,r,_,hp,rows,eu,_⟩:=recovered_map es v degree simple planar
  have ds := dart_count es v simple
  have card : 2*(Fintype.card (Vertex es v)+Fintype.card (Classes (forward degree simple hp r)))=
      Fintype.card (Dart es v)+4 := by
    simp only [Nat.card_eq_fintype_card] at ds eu
    omega
  let M := mapData degree simple hp r
  refine ⟨P,r,rows,hp,fun outer => ?_⟩
  let K := disk M (simple_dart (es:=es) (v:=v)) (covers degree simple hp r) (paths degree simple hp r) card outer
  exact ⟨K,rfl,rfl,rfl⟩

end

end MostLikelyDelaunay.GridRecoveredDisk
