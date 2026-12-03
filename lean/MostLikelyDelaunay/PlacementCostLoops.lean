-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.PlacementCostExpr

namespace MostLikelyDelaunay.PlacementCost

open GridCurves PlacementCostExpr RationalClearanceBits

def scan (n cost : ℕ) := 1+n*(cost+1)

theorem scan_mono {n m a b : ℕ} (h : n≤m) (u : a≤b) : scan n a ≤ scan m b := by
  unfold scan; gcongr

def every (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true,1)
  | a::as =>
    let t := f a
    let r := every f as
    (t.1 && r.1,t.2+r.2+1)

theorem every_true (f : α → Bool × ℕ) (xs : List α) :
    (every f xs).1 = true ↔ ∀x∈xs, (f x).1 = true := by
  induction xs <;> simp [every, *]

theorem every_bound (f : α → Bool × ℕ) (xs : List α) (M : ℕ)
    (h : ∀ x∈xs, (f x).2 ≤ M) : (every f xs).2 ≤ scan xs.length M := by
  induction xs with
  | nil => simp [every,scan]
  | cons x xs ih =>
    have a := h x (.head ..)
    have b := ih (fun y hy => h y (.tail _ hy))
    simp only [every,List.length_cons,scan,Nat.add_mul,one_mul] at b ⊢
    omega

def first (f : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none,1)
  | x::xs =>
    let t := f x
    if t.1 then (some x,t.2+1) else
    let r := first f xs
    (r.1,t.2+r.2+1)

theorem first_value (f : α → Bool × ℕ) (xs : List α) :
    (first f xs).1 = xs.find? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).1 <;> simp [first,List.find?,h,ih]

theorem first_bound (f : α → Bool × ℕ) (xs : List α) (M : ℕ)
    (h : ∀ x∈xs, (f x).2 ≤ M) : (first f xs).2 ≤ scan xs.length M := by
  induction xs with
  | nil => simp [first,scan]
  | cons x xs ih =>
    have a := h x (.head ..)
    have b := ih (fun y hy => h y (.tail _ hy))
    simp only [scan,List.length_cons,Nat.add_mul,one_mul] at b ⊢
    cases eq : (f x).1 <;> simp only [first,eq,Bool.false_eq_true,ite_false,ite_true] <;> omega

def different (a b : Point) : Bool × ℕ :=
  (decide (a≠b),tick (max (bits a.1) (bits b.1))+tick (max (bits a.2) (bits b.2))+1)

def neqBudget (B : ℕ) := 2*tick (B+1)+1

theorem different_bound {a b : Point} {B : ℕ} (ha : pointBound a B) (hb : pointBound b B) :
    (different a b).2 ≤ neqBudget B := by
  have x := tick_mono (max_le (bits_le ha.1) (bits_le hb.1))
  have y := tick_mono (max_le (bits_le ha.2) (bits_le hb.2))
  dsimp [different,neqBudget]; omega

def distinctCount : List Point → ℕ × ℕ
  | [] => (0,1)
  | x::xs =>
    let a := every (different x) xs
    let r := distinctCount xs
    (if a.1 then r.1+1 else r.1,a.2+r.2+tick (bits (r.1:ℚ))+1)

theorem distinctCount_value (ps : List Point) : (distinctCount ps).1 = ps.toFinset.card := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    have h : (every (different x) xs).1 = true ↔ x∉xs := by
      rw [every_true]; simp only [different,decide_eq_true_eq]
      exact ⟨fun h m => h x m rfl, fun h y m eq => h (eq ▸ m)⟩
    simp only [distinctCount,List.toFinset_cons,ih]
    by_cases hx : x∈xs <;> simp [h,hx]

def countBudget (n B : ℕ) := 1+n*(scan n (neqBudget B)+tick (n+2)+1)

theorem count_bound (ps : List Point) {B : ℕ} (h : ∀x∈ps, pointBound x B) :
    (distinctCount ps).2 ≤ countBudget ps.length B := by
  induction ps with
  | nil => simp [distinctCount,countBudget]
  | cons x xs ih =>
    have hx := h x (.head ..)
    have hs := fun y (hy : y∈xs) => h y (.tail _ hy)
    have a := every_bound (different x) xs (neqBudget B) (fun y hy => different_bound hx (hs y hy))
    have b := ih hs
    have d : (distinctCount xs).1 ≤ xs.length := by rw [distinctCount_value]; exact List.toFinset_card_le xs
    have pow : (distinctCount xs).1 ≤ 2^(xs.length+1) :=
      d.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    have c := tick_mono (bits_le (nat_bounded pow))
    have sc := scan_mono (Nat.le_succ xs.length) (le_refl (neqBudget B))
    have tc := tick_mono (Nat.le_succ (xs.length+2))
    change scan xs.length (neqBudget B) ≤ scan (xs.length+1) (neqBudget B) at sc
    change tick (xs.length+2) ≤ tick (xs.length+1+2) at tc
    change tick (bits ((distinctCount xs).1:ℚ)) ≤ tick (xs.length+2) at c
    have grow : xs.length*(scan xs.length (neqBudget B)+tick (xs.length+2)+1) ≤
        xs.length*(scan (xs.length+1) (neqBudget B)+tick (xs.length+1+2)+1) := by gcongr
    simp only [distinctCount,List.length_cons,countBudget,Nat.add_mul,one_mul] at b ⊢
    omega

end MostLikelyDelaunay.PlacementCost
