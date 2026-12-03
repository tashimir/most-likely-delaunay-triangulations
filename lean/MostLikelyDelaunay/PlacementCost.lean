-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.PlacementCostFresh
import MostLikelyDelaunay.PlacementCostGrid

namespace MostLikelyDelaunay.PlacementCost

open GridCurves PlacementCostExpr RationalClearanceBits GenericPlacement

def selectList (ps : List Point) (p : Point) (δ : ℚ) : Point × ℕ :=
  let n := distinctCount ps
  let k := n.1^3+1
  let xs := gridRows p δ k
  let ans := first (fresh ps) xs.1
  (ans.1.getD p,n.2+xs.2+ans.2+5*tick (bits ((k+1:ℕ):ℚ))+1)

theorem selectList_value (ps : List Point) (p : Point) (δ : ℚ) :
    (selectList ps p δ).1 = GenericPlacement.select ps.toFinset p δ := by
  have eq : (fun x => (fresh ps x).1) = (fun x => decide (RationalGridInsertion.Fresh ps.toFinset x)) := by
    funext x
    by_cases h : RationalGridInsertion.Fresh ps.toFinset x
    · simp [h,(fresh_true ps x).mpr h]
    · have v : (fresh ps x).1 = false := by
        cases z : (fresh ps x).1
        · rfl
        · exact False.elim (h ((fresh_true ps x).mp z))
      simp [h,v]
  simp only [selectList,select,first_value,gridRows_value,distinctCount_value,width,eq]

def widthCap (n : ℕ) := n^3+1
def siteBits (k B : ℕ) := B+B+2*(k+1)+1

def atWidth (n k B : ℕ) :=
  countBudget n B + gridBudget k B + scan (k^2) (freshBudget n (siteBits k B)) + 5*tick (k+2)+1

def budget (n B : ℕ) := atWidth n (widthCap n) B

theorem atWidth_mono {n m k k' B C : ℕ} (hn : n≤m) (hk : k≤k') (hB : B≤C) :
    atWidth n k B ≤ atWidth m k' C := by
  dsimp only [atWidth,countBudget,gridBudget,freshBudget,pointBudget,siteBits,atomBudget,neqBudget,scan,tick]
  gcongr

theorem budget_mono {n m B C : ℕ} (hn : n≤m) (hb : B≤C) : budget n B ≤ budget m C := by
  apply atWidth_mono hn _ hb
  unfold widthCap; gcongr

theorem selectList_bound (ps : List Point) (p : Point) (δ : ℚ) (B : ℕ)
    (hs : ∀ x∈ps, pointBound x B) (hp : pointBound p B) (hd : bounded δ B) :
    (selectList ps p δ).2 ≤ budget ps.length B := by
  let k := (distinctCount ps).1^3+1
  have key : k ≤ widthCap ps.length := by
    dsimp [k,widthCap]; rw [distinctCount_value]; gcongr; exact List.toFinset_card_le ps
  have hsites : ∀a∈ps, pointBound a (siteBits k B) := by
    intro a ha
    have grow : B ≤ siteBits k B := by unfold siteBits; omega
    exact ⟨weaken (hs a ha).1 grow,weaken (hs a ha).2 grow⟩
  have kw := (Nat.lt_two_pow_self (n:=k+1)).le
  have fr := first_bound (fresh ps) (gridRows p δ k).1 (freshBudget ps.length (siteBits k B)) (by
    intro x hx
    rw [gridRows_value] at hx
    have cap := RationalClearanceGridBits.square_bound hp hd kw ((InsertionBox.mem_candidates ..).mp hx)
    exact fresh_bound ps cap hsites)
  have len : (gridRows p δ k).1.length = k^2 := by
    rw [gridRows_value,InsertionBox.candidate_count,pow_two]
  rw [len] at fr
  have gr := gridRows_bound (k:=k) hp hd
  have cc := count_bound ps hs
  have tw := tick_mono (bits_le (nat_bounded kw))
  change _ ≤ tick (k+2) at tw
  apply le_trans (b:=atWidth ps.length k B) _ (atWidth_mono le_rfl key le_rfl)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cc gr) fr)
    (Nat.mul_le_mul_left _ tw)) 1

end MostLikelyDelaunay.PlacementCost
