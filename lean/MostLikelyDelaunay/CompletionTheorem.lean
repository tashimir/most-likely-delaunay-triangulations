-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompletionProgram
import MostLikelyDelaunay.FaceCostBox
import MostLikelyDelaunay.BitArithmeticFace
import MostLikelyDelaunay.PlacementCostBinary
import MostLikelyDelaunay.ExactCells
import MostLikelyDelaunay.LinearCompletion

namespace MostLikelyDelaunay.CompletionTheorem

open GridCurves ProtectedCells VoronoiSegment CompletionBudget

def algorithm := CompletionProgram.assemble FaceCost.selectC FaceCost.selectC_val FaceCost.boxCode

def output (ps cs : List Point) := algorithm.val (ps,cs)

def bitTime (ps cs : List Point) :=
  inputBits ps cs + 8*algorithm.cost (ps,cs) + siteBits (output ps cs) + 1

theorem same_completion (ps cs : List Point) :
    (output ps cs).toFinset = GuardedCompletion.run ps cs :=
  CompletionProgram.value _ _ _ FaceCost.boxCode_val ps cs

theorem no_duplicates (ps cs : List Point) : (output ps cs).Nodup :=
  CompletionProgram.distinct ..

theorem polynomial_time : ∃ C k : ℕ, ∀ ps cs : List Point,
    bitTime ps cs ≤ C*((tape ps ++ tape cs).length+1)^k := by
  obtain ⟨c,k,work⟩ := CompletionProgram.bit_bound algorithm
  refine ⟨8*c+1,max 1 k,fun ps cs => ?_⟩
  let n := inputBits ps cs
  have h := work ps cs
  have size := output_length (output ps cs)
  have a : (n+1)^k ≤ (n+1)^max 1 k := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have b : n+1 ≤ (n+1)^max 1 k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=n+1) (by omega) (le_max_left 1 k)
  rw [input_length]
  change n+8*algorithm.cost (ps,cs)+siteBits (output ps cs)+1 ≤ (8*c+1)*(n+1)^max 1 k
  have step : FaceCost.width (output ps cs)+algorithm.cost (ps,cs) ≤ c*(n+1)^max 1 k :=
    h.trans (Nat.mul_le_mul_left c a)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem coordinate_bound (ps cs : List Point) {p : Point} (hp : p ∈ output ps cs) :
    RationalClearanceBits.pointBound p (bitTime ps cs) := by
  apply point_mono ((list_bound _).2 _ hp)
  unfold bitTime
  omega

def Specification (ps cs : List Point) : Prop :=
  let T := (output ps cs).toFinset
  let g := GuardedCompletion.guards ps cs
  let G : Set Center := {realPoint g.left,realPoint g.right,realPoint g.top}
  (output ps cs).Nodup ∧ ps.toFinset ⊆ T ∧
  0 < orient g.left g.right g.top ∧ FaceSites.face T = convexHull ℝ G ∧
  (∀ x∈T, realPoint x ∉ G → realPoint x ∈ interior (convexHull ℝ G)) ∧
  (∀ c ∈ cs.toFinset, T.filter (fun x => sq x c ≤ 1) = ps.toFinset.filter (fun x => sq x c = 1)) ∧
  (∀ o r, (EmptyDisk T o r ∧ 4 ≤ (FaceBoxes.sites T (o,r)).card) ↔
     FaceBoxes.kept (cs.toFinset.image realPoint) o r) ∧
  (output ps cs).length ≤ 8*cs.toFinset.card+4

theorem cell_completion_cost : ∃ C k : ℕ, ∀ ps cs : List Point,
    (∀ u ∈ cs.toFinset, ∀ v ∈ cs.toFinset, u ≠ v → 4 ≤ sq u v) →
    (∀ c ∈ cs.toFinset, ∀ x ∈ ps.toFinset, 1 ≤ sq x c) →
    (∀ x∈ps.toFinset, ∃ c∈cs.toFinset, sq x c = 1) →
    (∀ c∈cs.toFinset, (ps.toFinset.filter (fun x => sq x c = 1)).card = 4) →
    Specification ps cs ∧ bitTime ps cs ≤ C*((tape ps ++ tape cs).length+1)^k := by
  obtain ⟨C,k,time⟩ := polynomial_time
  refine ⟨C,k,fun ps cs sep empty cover four => ⟨?_,time ps cs⟩⟩
  obtain ⟨old,orient,hull,keep,_⟩ := GuardedCompletion.complete ps cs sep empty
  have count := (LinearCompletion.four_site_cells ps cs sep empty cover four).1
  have len : (output ps cs).length = (GuardedCompletion.run ps cs).card := by
    rw [← same_completion,List.toFinset_card_of_nodup (no_duplicates ps cs)]
  unfold Specification; dsimp only
  rw [same_completion,len]
  refine ⟨no_duplicates ps cs,old,orient,hull,GuardedCompletion.strict_hull ps cs sep empty,?_,
    ExactCells.empty_four_iff ps cs sep empty four,count⟩
  intro c hc
  rw [keep c hc]
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨m,b⟩ => ⟨m,le_antisymm b (empty c hc x m)⟩,fun ⟨m,b⟩ => ⟨m,b.le⟩⟩

end MostLikelyDelaunay.CompletionTheorem
