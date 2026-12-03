-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredOldStars
import MostLikelyDelaunay.GridRecoveredActive

namespace MostLikelyDelaunay.GridRecoveredNumericRotation

open GridForest GridEdgeListProducer PlaneEmbeddingForest PlaneEmbeddingInput PlaneEmbeddingXor
  PlaneEmbeddingOrder PlaneEmbeddingProducer PlaneEmbeddingRotationRows PlaneEmbeddingDartTable
  BitGridInputOrbitTransfer BitGridInputFirstReturn GridRecoveredFaceIndex GridRecoveredLabels
  GridTriangularCollar GridRecoveredMap GridRecoveredStars GridRecoveredOldStars

variable {n : ℕ} {es : Edges (Fin n)} {v : Fin n} {P : Component n}
  (degree : ∀ u,(atVertex es u).length=3) (simple : (darts es).Nodup)
  (hp : (blocks es)[v]=some P) (x : Row (n+1))

private theorem corner_period {D V F : Type} (m : MapData D V F) (d : D) :
    Function.minimalPeriod (around m) (d,Side.ca)=5 := by
  have hp₅ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply Function.minimalPeriod_eq_prime (corner_rotation m d)
  intro eq
  have ne : Side.c'c≠Side.ca := by decide
  exact ne (congrArg Prod.snd eq)

private theorem hub_period {D V F : Type} (m : MapData D V F) (d : D) :
    Function.minimalPeriod (around m) (d,Side.hc)=Function.minimalPeriod (m.step.symm : D→D) d := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change ((around m)^[k] (d,Side.hc)=(d,Side.hc)) ↔ _
  rw [hub_iter]
  exact ⟨fun eq => congrArg Prod.fst eq,fun eq => congrArg (fun j => (j,Side.hc)) eq⟩

theorem full_star (seed : Arc) (u : Node (Vertex es v) (Dart es v) (Classes (forward degree simple hp x))) :
    ∃ p : Dart es v × Side,start (mapData degree simple hp x) p=u ∧
    (collar n (output x P) seed).2.1 (GridRecoveredLabels.label degree simple hp x u)=
      destinations (mapData degree simple hp x) (GridRecoveredLabels.label degree simple hp x) p
        (Function.minimalPeriod (around (mapData degree simple hp x)) p) := by
  cases u with
  | old w =>
    obtain ⟨d,src,adj,period⟩ := old_star degree simple hp x seed w
    exact ⟨(d,.ab),congrArg Node.old src,period.symm ▸ adj⟩
  | corner d =>
    exact ⟨(d,.ca),rfl,(corner_period _ d).symm ▸ corner_star degree simple hp x seed d⟩
  | hub z =>
    obtain ⟨q,src,adj⟩ := hub_star degree simple hp x seed z
    exact ⟨(q,.hc),congrArg Node.hub src,(hub_period _ q).symm ▸ adj⟩

end MostLikelyDelaunay.GridRecoveredNumericRotation
