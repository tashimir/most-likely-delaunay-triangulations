-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingRotationBits

namespace MostLikelyDelaunay.GridDiskRotationBudget

theorem time (m : ℕ) : PlaneEmbeddingRotationBits.budget (2*m) m≤10000000*(m+1)^7 := by
  unfold PlaneEmbeddingRotationBits.budget PlaneEmbeddingRotationBits.unit PlaneEmbeddingCost.budget
    PlaneEmbeddingBuildBits.seedBudget PlaneEmbeddingBuildBits.stepBudget PlaneEmbeddingBuildBits.slot
    PlaneEmbeddingMatrixBits.rowBound PlaneEmbeddingMatrixBits.nodeCost
  nlinarith only [Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4),
    Nat.zero_le (m^5),Nat.zero_le (m^6),Nat.zero_le (m^7)]

end MostLikelyDelaunay.GridDiskRotationBudget
