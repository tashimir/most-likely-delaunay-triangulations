-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredLabels
import MostLikelyDelaunay.GridCollarCells

namespace MostLikelyDelaunay.GridRecoveredOuterSeed

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn GridRecoveredLabels GridRecoveredFaceIndex
  GridTriangularCollar GridRecoveredMap

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

include degree hp in
theorem first : ∃ d : Dart es v,(arcRows (output x P)).head?=some (encode d) := by
  obtain ⟨r,seen,_⟩:=List.mem_map.mp ((presence es v v P hp x).2 rfl)
  obtain ⟨u,a,b,c,rfl,_⟩:=members es degree v P hp x r seen
  have inside : (u.val,a.val)∈arcRows (output x P) :=
    List.mem_flatMap.mpr ⟨_,seen,List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩⟩
  cases h : arcRows (output x P) with
  | nil => simp [h] at inside
  | cons e rest =>
    have inTable : e∈arcRows (output x P) := by simp [h]
    obtain ⟨d,eq⟩ := (table_mem degree hp x e).1 inTable
    exact ⟨d,congrArg some eq.symm⟩

theorem boundary_names (d : Dart es v) :
    [(encode d).1,(collar n (output x P) (encode d)).2.2,(encode d).2]=
      [Node.old (tail d),.corner d,.old (tail (twin d))].map (GridRecoveredLabels.label degree simple hp x) := rfl

theorem outer_triangle (d : Dart es v)
    [DecidableEq (Classes (forward degree simple hp x))] :
    ([(encode d).1,(collar n (output x P) (encode d)).2.2,(encode d).2] : List ℕ).toFinset=
      (GridCollarCells.triangle (mapData degree simple hp x) (d,0)).image (GridRecoveredLabels.label degree simple hp x) := by
  rw [boundary_names degree simple hp x]
  simp [GridCollarCells.triangle,Finset.pair_comm]
  rfl

end MostLikelyDelaunay.GridRecoveredOuterSeed
