-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.FaceCostLanguage

namespace MostLikelyDelaunay.CatalogueLists

open FaceCost FaceCost.Code

theorem append_width [Width α] (xs ys : List α) : width (xs++ys)+1 = width xs+width ys := by
  induction xs with
  | nil => change width ys+1 = 1+width ys; omega
  | cons x xs ih =>
    change width x+1+width (xs++ys)+1 = width x+1+width xs+width ys
    omega

private theorem flat_width [Width α] (xs : List (List α)) : width xs.flatten ≤ width xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    change width (u++us.flatten) ≤ width u+1+width us
    have := append_width u us.flatten
    omega

def flatC [Width α] : Code (List (List α)) (List α) where
  val := List.flatten
  cost xs := (xs.length+1)*(width xs+1)
  cap := .plus .var (.times (.plus .var (.k 1)) (.plus .var (.k 1)))
  valid xs := Nat.add_le_add (flat_width xs) (Nat.mul_le_mul_right _ (Nat.add_le_add_right (length_le_width xs) 1))

private def kept (xs : List (Bool × α)) := (xs.filter Prod.fst).map Prod.snd

private theorem kept_width [Width α] (xs : List (Bool × α)) : width (kept xs) ≤ width xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,y⟩ := x
    cases b
    · change width (kept xs) ≤ (1+width y+1)+1+width xs; omega
    · change width y+1+width (kept xs) ≤ (1+width y+1)+1+width xs; omega

def keepC [Width α] : Code (List (Bool × α)) (List α) :=
  ⟨kept,width,.times (.k 2) .var,fun x => by
    change _ ≤ 2*width x; have := kept_width x; omega⟩

def filterWith [Width α] [Width β] (xs : Code α (List β)) (pred : Code (α × β) Bool) :
    Code α (List β) := compose keepC (mapWith xs (pair pred sndC))

theorem filter_val [Width α] [Width β] (xs : Code α (List β)) (pred : Code (α × β) Bool) (x : α) :
    (filterWith xs pred).val x = (xs.val x).filter (fun y => pred.val (x,y)) := by
  change kept ((xs.val x).map (fun y => (pred.val (x,y),y))) = _
  generalize xs.val x = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases h : pred.val (x,y) <;> simp [kept,h] at ih ⊢ <;> exact ih

def flatWith [Width α] [Width β] [Width γ] (xs : Code α (List β))
    (body : Code (α × β) (List γ)) : Code α (List γ) := compose flatC (mapWith xs body)

private theorem sub_width [Width α] {xs ys : List α} (h : xs.Sublist ys) : width xs ≤ width ys := by
  induction h with
  | slnil => rfl
  | cons x _ ih => exact ih.trans (Nat.le_add_left ..)
  | cons_cons x _ ih => exact Nat.add_le_add_left ih _

private def searchCost [Width α] (eqc : Code (α × α) Bool) (x : α) : List α → ℕ
  | [] => 1
  | y::ys => width (x,y)+eqc.cost (x,y)+2+searchCost eqc x ys

private def uniqueCost [Width α] (eqc : Code (α × α) Bool) : List α → ℕ
  | [] => 1
  | x::xs => searchCost eqc x xs+width x+2+uniqueCost eqc xs

private def membership (eqc : α × α → Bool) (x : α) (xs : List α) := xs.any (fun y => eqc (x,y))

private def unique (eqc : α × α → Bool) : List α → List α
  | [] => []
  | x::xs => if membership eqc x xs then unique eqc xs else x::unique eqc xs

private theorem unique_val [DecidableEq α] {eqc : α × α → Bool}
    (ok : ∀ x y, eqc (x,y)=decide (x=y)) (xs : List α) : unique eqc xs=xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x∈xs
    · simp [unique,membership,ok,h,ih,List.dedup_cons_of_mem h]
    · simp [unique,membership,ok,h,ih,List.dedup_cons_of_notMem h]

def dedupC [Width α] [DecidableEq α] (eqc : Code (α × α) Bool)
    (ok : ∀ x y, eqc.val (x,y)=decide (x=y)) : Code (List α) (List α) where
  val := unique eqc.val
  cost := uniqueCost eqc
  cap := let t := P.plus (.times (.k 2) .var) (.k 1)
         let step := P.plus (.plus t (.comp eqc.cap t)) (.k 2)
         .plus .var (.plus (.times .var (.plus (.plus (.times .var step) .var) (.k 3))) (.k 1))
  valid xs := by
    let N := width xs
    let T := 2*N+1
    let step := T+eqc.cap.atN T+2
    have sr (x : α) (xh : width x ≤ N) (ys : List α) (h : ∀ y∈ys, width y≤N) :
        searchCost eqc x ys ≤ ys.length*step+1 := by
      induction ys with
      | nil => simp [searchCost]
      | cons y ys ih =>
        have wy := h y (by simp)
        have w : width (x,y) ≤ T := by change width x+width y+1 ≤ 2*N+1; omega
        have cost := (eqc.valid (x,y)).trans (eqc.cap.monotone w)
        have hrec := ih (fun z hz => h z (by simp [hz]))
        dsimp only [searchCost,List.length_cons]
        rw [Nat.add_mul,one_mul]; have he : step = T+eqc.cap.atN T+2 := rfl; omega
    have unc (ys : List α) (h : width ys ≤ N) :
        uniqueCost eqc ys ≤ ys.length*(N*step+N+3)+1 := by
      induction ys with
      | nil => simp [uniqueCost]
      | cons y ys ih =>
        change width y+1+width ys ≤ N at h
        have wy : width y ≤ N := by omega
        have wt : width ys ≤ N := by omega
        have len := (length_le_width ys).trans wt
        have tail := ih wt
        have s := (sr y wy ys (fun z hz => (width_le_of_mem hz).trans wt)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right step len) 1)
        dsimp only [uniqueCost,List.length_cons]
        rw [Nat.add_mul,one_mul]; omega
    rw [unique_val ok]
    have size := sub_width (List.dedup_sublist xs)
    exact Nat.add_le_add size ((unc xs le_rfl).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (length_le_width xs)) 1))

theorem dedup_val [Width α] [DecidableEq α] (f : Code (α × α) Bool)
    (ok : ∀ x y, f.val (x,y)=decide (x=y)) (xs : List α) :
    (dedupC f ok).val xs = xs.dedup := unique_val ok xs

end MostLikelyDelaunay.CatalogueLists
