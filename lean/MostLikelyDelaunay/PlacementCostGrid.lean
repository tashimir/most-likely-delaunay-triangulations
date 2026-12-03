-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.PlacementCostLoops

namespace MostLikelyDelaunay.PlacementCost

open GridCurves PlacementCostExpr RationalClearanceBits

def mapped (f : α→β×ℕ) : List α → List β × ℕ
  | [] => ([],1)
  | x::xs =>
    let y := f x
    let r := mapped f xs
    (y.1::r.1,y.2+r.2+1)

theorem mapped_value (f : α→β×ℕ) (xs : List α) :
    (mapped f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs <;> simp [mapped, *]

theorem mapped_bound (f : α→β×ℕ) (xs : List α) (M : ℕ) (h : ∀ x∈xs, (f x).2 ≤ M) :
    (mapped f xs).2 ≤ scan xs.length M := by
  induction xs with
  | nil => simp [mapped,scan]
  | cons x xs ih =>
    have a := h x (.head ..)
    have b := ih (fun y hy => h y (.tail _ hy))
    simp only [mapped,List.length_cons,scan,Nat.add_mul,one_mul] at b ⊢
    omega

def gridPoint (p : Point) (δ : ℚ) (k i j : ℕ) : Point × ℕ :=
  let x := grid p.1 δ k i
  let y := grid p.2 δ k j
  ((val x,val y),work x+work y+3*tick (bits ((k+1 : ℕ):ℚ))+1)

theorem gridPoint_value (p : Point) (δ : ℚ) (k i j : ℕ) :
    (gridPoint p δ k i j).1 = (InsertionBox.coord p.1 δ k i,InsertionBox.coord p.2 δ k j) := by
  simp only [gridPoint,grid_value]

theorem weaken {x : ℚ} {A B : ℕ} (h : bounded x A) (grow : A≤B) : bounded x B :=
  h.trans (Nat.pow_le_pow_right (by decide) grow)

def pointBudget (k B : ℕ) := 20*tick (7*(B+k+3)+1)+1

theorem gridPoint_bound {p : Point} {δ : ℚ} {B k i j : ℕ} (hp : pointBound p B)
    (hd : bounded δ B) (hi : i<k) (hj : j<k) :
    (gridPoint p δ k i j).2 ≤ pointBudget k B := by
  let M := B+k+2
  have kn : k+1 ≤ 2^M := (le_of_lt (Nat.lt_two_pow_self (n := k+1))).trans
    (Nat.pow_le_pow_right (by decide) (show k+1≤M by dsimp [M]; omega))
  have z : ∀ a b, bounded a B → b<k → boundedLeaves M (grid a δ k b) := by
    intro a b ha hb
    exact ⟨weaken ha (by dsimp [M]; omega),⟨weaken hd (by dsimp [M]; omega),
      nat_bounded (show b+1≤2^M by omega)⟩,nat_bounded kn⟩
  obtain ⟨_,x⟩ := safe _ (z _ _ hp.1 hi)
  obtain ⟨_,y⟩ := safe _ (z _ _ hp.2 hj)
  change _ ≤ 7*tick (7*(M+1)+1) at x y
  have t := tick_mono ((bits_le (nat_bounded kn)).trans (show M+1 ≤ 7*(M+1)+1 by omega))
  change _ ≤ 20*tick (7*(M+1)+1)+1
  dsimp only [gridPoint]
  omega

def gridRows (p : Point) (δ : ℚ) (k : ℕ) : List Point × ℕ :=
  let ix := List.range k
  let rows := mapped (fun i => mapped (gridPoint p δ k i) ix) ix
  (rows.1.flatten, rows.2+(k+1)^2*tick (bits ((k+1:ℕ):ℚ))+1)

theorem gridRows_value (p : Point) (δ : ℚ) (k : ℕ) :
    (gridRows p δ k).1 = InsertionBox.candidates p δ k := by
  simp [gridRows,mapped_value,gridPoint_value,InsertionBox.candidates,List.flatMap_def]

def gridBudget (k B : ℕ) :=
  scan k (scan k (pointBudget k B)) + (k+1)^2*tick (k+2)+1

theorem gridRows_bound {p : Point} {δ : ℚ} {k B : ℕ} (hp : pointBound p B)
    (hd : bounded δ B) : (gridRows p δ k).2 ≤ gridBudget k B := by
  have t := mapped_bound (fun i => mapped (gridPoint p δ k i) (List.range k)) (List.range k)
    (scan k (pointBudget k B)) (fun i hi => by
      simpa only [List.length_range] using mapped_bound (gridPoint p δ k i) (List.range k)
        (pointBudget k B) (fun j hj => gridPoint_bound hp hd (List.mem_range.mp hi) (List.mem_range.mp hj)))
  simp only [List.length_range] at t
  have w := tick_mono (bits_le (nat_bounded (Nat.lt_two_pow_self (n:=k+1)).le))
  unfold gridRows gridBudget
  exact Nat.add_le_add_right (Nat.add_le_add t (Nat.mul_le_mul_left _ w)) 1

end MostLikelyDelaunay.PlacementCost
