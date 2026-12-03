-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPositionsBits
import MostLikelyDelaunay.GridDiskRotationBudget
import MostLikelyDelaunay.GridMeasuredComponentBits

namespace MostLikelyDelaunay.GridDiskDenseBitTime
open FaceCost BitArithmeticWords PlaneEmbeddingForest BitGridInputEmbedding GridEdgeListProducer GridDiskPacked GridComponentSeparation

def measure (es : List (Port n)) (v : Fin n) : Meter (Option Table) :=
  let rs := PlaneEmbeddingRotationBits.run es v
  match rs.val with
  | none => ⟨none,rs.cost+1⟩
  | some rows =>
    let out := GridMeasuredComponentBits.component n rows
    ⟨out.val,rs.cost+out.cost+1⟩

def localBudget : P := .plus (.plus (.times (.k 10000000) (powP (.plus .var (.k 1)) 7))
  GridMeasuredComponentBits.bound) (.k 1)

theorem measured (es : List (Port n)) (v : Fin n) (degree : ∀ u,(atVertex es u).length=3)
    (simple : (darts es).Nodup) (planar : Spherical es v) :
    (measure es v).val=GridDiskPositionsBits.localAction es v ∧
    (measure es v).cost≤localBudget.atN es.length := by
  have time := (PlaneEmbeddingRotationBits.input_bound es v degree).trans (GridDiskRotationBudget.time _)
  have eq := PlaneEmbeddingRotationBits.exact_output es v
  simp only [measure,eq,GridDiskPositionsBits.localAction,localBudget,P.atN,powP_at]
  cases h : GridEdgeListProducer.rotation es v with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some rs =>
    obtain ⟨out,cost⟩ := GridMeasuredComponentBits.from_edges es v degree simple planar h
    exact ⟨out,by dsimp only;omega⟩

def run (es : List (Port n)) : Meter (Option (List Coord)) :=
  GridDiskPositionsBits.run es (measure es)

def bound : P := .plus (.times (.k 100000000) (powP (.plus .var (.k 1)) 4))
  (.times (.plus (.times (.k 2) .var) (.k 1)) localBudget)

theorem budgets (n m : ℕ) (small : n≤2*m) :
    GridDiskPositionsBits.budget n m (localBudget.atN m)≤bound.atN m := by
  have mono : GridDiskPositionsBits.budget n m (localBudget.atN m)≤
      GridDiskPositionsBits.budget (2*m) m (localBudget.atN m) := by
    dsimp only [GridDiskPositionsBits.budget,GridDiskPositionsBits.bits,GridCollarScanBits.slot]
    gcongr
  apply mono.trans
  unfold GridDiskPositionsBits.budget GridDiskPositionsBits.bits GridCollarScanBits.slot bound
  simp only [P.atN,powP_at]
  nlinarith only [Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4)]

theorem from_edges (es : List (Port n)) (degree : ∀ u,(atVertex es u).length=3)
    (simple : (darts es).Nodup) (planar : ∀ v∈roots es,Spherical es v) :
    (run es).val=positions es ∧ (run es).cost≤bound.atN es.length := by
  have hits := GridDiskPositionsBits.correct es (measure es) (localBudget.atN es.length)
    (fun v hv => measured es v degree simple (planar v hv))
  have size := PlaneEmbeddingHandshake.input_size es degree
  exact ⟨hits.1,hits.2.trans (budgets n es.length (by omega))⟩

end MostLikelyDelaunay.GridDiskDenseBitTime
