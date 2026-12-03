-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MostLikelyDelaunay.BitArithmeticFace

namespace MostLikelyDelaunay.LineSorting

open FaceCost BitArithmeticFace

def merge {α : Type} (cmp : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs,y::ys =>
      if cmp x y then
        let r:=merge cmp xs (y::ys)
        (x::r.1,1+r.2)
      else
        let r:=merge cmp (x::xs) ys
        (y::r.1,1+r.2)

theorem merge_spec {α} (cmp : α → α → Bool) (xs ys : List α) :
    (merge cmp xs ys).1=List.merge xs ys cmp ∧ (merge cmp xs ys).2≤xs.length+ys.length := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge]
    | cons y ys jy =>
      by_cases h : cmp x y
      · obtain ⟨v,b⟩ := ih (y::ys)
        constructor
        · simp [merge,h,v]
        · simp [merge,h]; simp only [List.length_cons] at b; omega
      · obtain ⟨v,b⟩ := jy
        constructor
        · simp [merge,h,v]
        · simp [merge,h]; simp only [List.length_cons] at b; omega

def sort {α : Type} (cmp : α → α → Bool) : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | k+1, xs =>
      let a:=sort cmp k (xs.take (2^k))
      let b:=sort cmp k (xs.drop (2^k))
      let c:=merge cmp a.1 b.1
      (c.1,a.2+b.2+c.2)

theorem perm {α} (cmp : α → α → Bool) (k : ℕ) (xs : List α) :
    (sort cmp k xs).1.Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    dsimp only [sort]
    rw [(merge_spec ..).1]
    simpa using (List.merge_perm_append cmp).trans ((ih (xs.take (2^k))).append (ih (xs.drop (2^k))))

theorem comparisons {α} (cmp : α → α → Bool) (k : ℕ) (xs : List α) :
    (sort cmp k xs).2≤xs.length*k := by
  induction k generalizing xs with
  | zero => simp [sort]
  | succ k ih =>
    let p:=xs.take (2^k)
    let q:=xs.drop (2^k)
    let a:=sort cmp k p
    let b:=sort cmp k q
    have hp := ih p; have hq := ih q
    have count := (merge_spec cmp a.1 b.1).2
    have la : a.1.length=p.length := (perm ..).length_eq
    have lb : b.1.length=q.length := (perm ..).length_eq
    have split : p.length+q.length=xs.length := by simp [p,q]; omega
    change a.2+b.2+(merge cmp a.1 b.1).2≤_
    rw [la,lb,split] at count
    have total := Nat.add_le_add hp hq
    change a.2+b.2≤_ at total
    rw [←Nat.add_mul,split] at total
    rw [Nat.mul_succ]; omega

theorem sorted {α} (cmp : α→α→Bool) (trans : ∀ a b c, cmp a b → cmp b c → cmp a c)
    (total : ∀ a b, cmp a b || cmp b a) (k : ℕ) (xs : List α) (room : xs.length≤2^k) :
    (sort cmp k xs).1.Pairwise (fun a b=>cmp a b) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sort]
    | cons x xs => cases xs with
      | nil => simp [sort]
      | cons y ys => simp at room
  | succ k ih =>
    dsimp only [sort]
    rw [(merge_spec ..).1]
    apply List.pairwise_merge trans total
    · exact ih _ (by simp)
    · exact ih _ (by simp; rw [pow_succ] at room; omega)

def run {α} (cmp : α→α→Bool) (xs : List α) := sort cmp (xs.length.log2+1) xs

theorem run_spec {α} (cmp : α→α→Bool) (trans : ∀ a b c, cmp a b → cmp b c → cmp a c)
    (total : ∀ a b, cmp a b || cmp b a) (xs : List α) :
    (run cmp xs).1.Perm xs ∧ (run cmp xs).1.Pairwise (fun a b=>cmp a b) ∧
      (run cmp xs).2≤xs.length*(xs.length.log2+1) :=
  ⟨perm ..,sorted cmp trans total _ _ Nat.lt_log2_self.le,comparisons ..⟩

end MostLikelyDelaunay.LineSorting
