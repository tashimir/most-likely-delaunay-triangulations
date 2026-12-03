-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutOrder
import MostLikelyDelaunay.FaceCostRational

namespace MostLikelyDelaunay.PlaneLayoutSortingCost

open FaceCost BitArithmeticWords

variable {A : Type} [Width A]

private theorem invariant {xs ys : List A} (h : xs.Perm ys) : width xs=width ys := by
  induction h with
  | nil => rfl
  | cons z h ih => exact congrArg (width z+1+·) ih
  | swap a b xs => change width b+1+(width a+1+width xs)=width a+1+(width b+1+width xs); omega
  | trans _ _ a b => exact a.trans b

def insertRun (cmp : Code (A × A) Bool) (v : A) : List A → Meter (List A)
  | [] => ⟨[v],width v+3⟩
  | x::xs =>
    let step := cmp.cost (v,x)
    if cmp.val (v,x) then ⟨v::x::xs,step+width (v::x::xs)+3⟩
    else
      let z := insertRun cmp v xs
      ⟨x::z.val,step+width x+4+z.cost⟩

theorem insert_value (cmp : Code (A × A) Bool) (x : A) (xs : List A) :
    (insertRun cmp x xs).val=PlaneLayoutOrder.insert (fun a b => cmp.val (a,b)) x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => dsimp [insertRun,PlaneLayoutOrder.insert]; split <;> simp_all only

private def unit (cmp : Code (A × A) Bool) (N : ℕ) := cmp.cap.atN (2*N+1)+2*N+8

private theorem insert_time (cmp : Code (A × A) Bool) (x : A) (xs : List A) (N : ℕ) (bound : width (x::xs)≤N) :
    (insertRun cmp x xs).cost≤(xs.length+1)*unit cmp N := by
  induction xs with
  | nil => change width x+3≤(0+1)*_; simp only [Nat.zero_add,Nat.one_mul,unit]
           change width x+1+1 ≤ N at bound; omega
  | cons y ys ih =>
    change width x+1+(width y+1+width ys)≤N at bound
    have xy : width (x,y)≤2*N+1 := by change width x+width y+1≤_; omega
    have step := ((Nat.le_add_left _ _).trans (cmp.valid (x,y))).trans (cmp.cap.monotone xy)
    have smaller : width (x::ys)≤N := by change width x+1+width ys≤_; omega
    have next := ih smaller
    have pos : unit cmp N≤(ys.length+1)*unit cmp N := by
      simpa only [one_mul] using Nat.mul_le_mul_right (unit cmp N) (show 1≤ys.length+1 by omega)
    change (insertRun cmp x (y::ys)).cost≤(ys.length+1+1)*unit cmp N
    rw [Nat.add_mul,Nat.one_mul]
    cases h : cmp.val (x,y) <;> simp only [insertRun,h,↓reduceIte]
    · change cmp.cost (x,y)+width y+4+(insertRun cmp x ys).cost≤_
      have h0 : cmp.cost (x,y)+width y+4≤unit cmp N := by unfold unit; omega
      omega
    · change cmp.cost (x,y)+(width x+1+(width y+1+width ys))+3≤_
      unfold unit at *; omega

def sortRun (cmp : Code (A × A) Bool) : List A → Meter (List A)
  | [] => ⟨[],1⟩
  | v::rs =>
    let tail := sortRun cmp rs
    let s := insertRun cmp v tail.val
    ⟨s.val,tail.cost+s.cost+width v+3⟩

theorem sort_value (cmp : Code (A × A) Bool) (xs : List A) :
    (sortRun cmp xs).val=PlaneLayoutOrder.columns (fun a b => cmp.val (a,b)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => dsimp [sortRun,PlaneLayoutOrder.columns]; rw [insert_value,ih]

theorem sort_time (cmp : Code (A × A) Bool) (xs : List A) (N : ℕ) (bound : width xs≤N) :
    (sortRun cmp xs).cost≤(xs.length+1)^2*(unit cmp N+N+4) := by
  induction xs with
  | nil => simp [sortRun,unit]
  | cons x xs ih =>
    have size : width x+1+width xs≤N := bound
    have t := ih (show width xs≤N by omega)
    have perm : (sortRun cmp xs).val.Perm xs := (sort_value cmp xs) ▸ PlaneLayoutOrder.columns_perm _ _
    have w := invariant perm; have l := perm.length_eq
    have b : width (x::(sortRun cmp xs).val)≤N := by change width x+1+width (sortRun cmp xs).val≤N; rwa [w]
    have u := insert_time cmp x (sortRun cmp xs).val N b
    rw [l] at u
    change (sortRun cmp xs).cost+(insertRun cmp x (sortRun cmp xs).val).cost+width x+3≤(xs.length+1+1)^2*_
    let k := unit cmp N+N+4
    have add : (xs.length+1)*unit cmp N≤(xs.length+1)*k := Nat.mul_le_mul_left _ (by dsimp [k]; omega)
    have xle : width x+3≤k := by dsimp [k]; omega
    change _ ≤ (xs.length+1+1)^2*k
    change _ ≤ (xs.length+1)^2*k at t
    calc _ ≤ (xs.length+1)^2*k+(xs.length+1)*k+k := by omega
         _ ≤ _ := by nlinarith [Nat.zero_le ((xs.length+1)*k)]

def sortCode (cmp : Code (A × A) Bool) : Code (List A) (List A) where
  val xs := (sortRun cmp xs).val
  cost xs := (sortRun cmp xs).cost
  cap := .plus .var (.times (.times (.plus .var (.k 1)) (.plus .var (.k 1)))
    (.plus (.comp cmp.cap (.plus (.times (.k 2) .var) (.k 1))) (.plus (.times (.k 3) .var) (.k 12))))
  valid xs := by
    have h := sort_time cmp xs (width xs) le_rfl
    have perm : (sortRun cmp xs).val.Perm xs := (sort_value cmp xs) ▸ PlaneLayoutOrder.columns_perm _ _
    have w := invariant perm
    have lens : xs.length+1≤width xs+1 := Nat.add_le_add_right (length_le_width xs) 1
    have grow := Nat.mul_le_mul_right (unit cmp (width xs)+width xs+4) (Nat.pow_le_pow_left lens 2)
    apply (Nat.add_le_add w.le (h.trans grow)).trans_eq
    dsimp [P.atN,unit]; ring

end MostLikelyDelaunay.PlaneLayoutSortingCost
