-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputOrbitWalk
import MostLikelyDelaunay.PlaneEmbeddingRotationRows

namespace MostLikelyDelaunay.BitGridInputOriginalEuler

open GridForest PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingPorts PlaneEmbeddingTree
  PlaneEmbeddingXor PlaneEmbeddingOrder PlaneEmbeddingSplice PlaneEmbeddingProducer PlaneEmbeddingHandshake
  BitGridInputEmbedding BitGridInputComputedFaces BitGridInputOrbitTransfer BitGridInputOrbitWalk
  BitGridInputFirstReturn PlaneEmbeddingRotationRows

variable {n : ℕ}

noncomputable def faceEquivalence {es : Edges (Fin n)} {v : Fin n}
    (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup)
    {P : Component n} (hp : (blocks es)[v]=some P) (r : Row (n+1)) :
    Classes (forward degree simple hp r) ≃ (pairing (rawSlots es v P r degree simple hp)).Faces :=
  correspondence degree simple hp r _ (forward_head degree simple hp r) (forward_back degree simple hp r)
    (adapt degree simple hp r _ (forward_head degree simple hp r) (forward_back degree simple hp r) (forward_incidence degree simple hp r))

theorem original_euler (es : Edges (Fin n)) (v : Fin n)
    (degree : ∀ w,(atVertex es w).length=3) (simple : (darts es).Nodup) (planar : Spherical es v) :
    ∃ P r, rotation es v=some (P,r) ∧ ∃ hp : (blocks es)[v]=some P,
      GridEdgeListProducer.rotation es v=some (output r P) ∧
      Nat.card (Classes (forward degree simple hp r))=(chordList es v).length+1 ∧
      (localVertices es v).card+Nat.card (Classes (forward degree simple hp r))=(localEdges es v).length+2 := by
  obtain ⟨P,r,out,hp,compressed⟩ := computed_euler es v degree simple planar
  have normal := out
  simp [rotation,hp] at normal
  subst r
  let r := (solve (n+1) (PlaneEmbeddingChords.matrix (rooted P) (terminalPairs P es v))).val
  have faces : Nat.card (Classes (forward degree simple hp r))=(chordList es v).length+1 := by
    rw [Nat.card_congr (faceEquivalence degree simple hp r),Nat.card_eq_fintype_card]
    exact compressed
  obtain ⟨f,_,_,euler,_⟩:=planar
  have correct := face_count es v P degree simple hp f euler
  refine ⟨P,r,out,hp,?_,faces,?_⟩
  · simp [GridEdgeListProducer.rotation,hp,output,r]
  · omega

end MostLikelyDelaunay.BitGridInputOriginalEuler
