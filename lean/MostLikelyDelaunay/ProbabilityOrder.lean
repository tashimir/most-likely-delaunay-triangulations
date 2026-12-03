-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilitySites

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CycleRecords CellRealization

private theorem aux_eval (f p : Grid) (xs : List Grid) (k : ℕ) (hk : k < xs.length) :
    (aux f p xs)[k]! = ((if k=0 then p else xs[k-1]!,xs[k]!),
      if k+1<xs.length then xs[k+1]! else f) := by
  induction k generalizing xs p with
  | zero =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      cases xs with
      | nil => simp [aux]
      | cons x' xs => simp [aux]
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      have h : k<xs.length := by simpa using hk
      simp only [aux,List.getElem!_cons_succ,Nat.add_one_ne_zero,ite_false,
        Nat.add_sub_cancel,List.length_cons,Nat.add_lt_add_iff_right]
      rw [ih x xs h]
      cases k <;> simp

private theorem prev_pair (xs : List Grid) (i : Fin (windows xs).length) :
    ((windows xs).get (pred i)).2 = ((windows xs).get i).1.2 ∧
    ((windows xs).get (pred i)).1.2 = ((windows xs).get i).1.1 := by
  have len : (windows xs).length=xs.length := by simpa using congrArg List.length (middle xs)
  have en : xs≠[] := by intro eq; have h : i.val<xs.length := len ▸ i.isLt; simp [eq] at h
  have get (q : Fin (windows xs).length) :
      (windows xs).get q=((if q.val=0 then xs.getLastD (0,0) else xs[q.val-1]!,xs[q.val]!),
      if q.val+1<xs.length then xs[q.val+1]! else xs.headD (0,0)) := by
    change (windows xs)[q.val]=_
    rw [← getElem!_pos (windows xs) q.val q.isLt]
    exact aux_eval _ _ _ _ (len ▸ q.isLt)
  rw [get,get]
  simp only [pred, len]
  by_cases e : i.val=0
  · simp only [e,ite_true]
    have z : 0 < xs.length := by have := i.isLt; omega
    have eHead : xs.headD (0,0)=xs[0]! := by cases xs <;> simp_all
    have eLast : xs.getLastD (0,0)=xs[xs.length-1]! := by
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast en]; change xs.getLast en = _; rw [List.getLast_eq_getElem en,getElem!_pos _ _ (by omega)]
    simp only [show ¬xs.length-1+1<xs.length by omega,ite_false]; exact ⟨eHead,eLast.symm⟩
  · simp only [e,ite_false]
    have h := i.isLt
    have he : i.val-1+1=i.val := by omega
    simp [he,show i.val<xs.length by omega]

theorem predecessor_windows (D : Bars n m) {v : Fin n} (q : Id D v) :
    (window D (pred q)).2=(window D q).1.2 ∧
    (window D (pred q)).1.2=(window D q).1.1 := prev_pair ..

end MostLikelyDelaunay.Probability
