-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPeelState
import MostLikelyDelaunay.GridDiskNonalternating

namespace MostLikelyDelaunay.GridDiskCyclicIndex
open GridDiskPeel GridDiskStars GridDiskNonalternating
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem extend {x u v : V} {xs : List V} (h : path x xs u v) (ys : List V) : path x (xs++ys) u v := by
  induction xs generalizing x with
  | nil => exact h.elim
  | cons y xs ih =>
    rcases h with s|s
    · exact .inl s
    · exact .inr (ih s)

omit [DecidableEq V] in
private theorem step_path (x : V) (xs : List V) (k : ℕ) (h : k<xs.length) :
    path x xs ((x::xs)[k]'(by simp; omega)) xs[k] := by
  induction xs generalizing k x with
  | nil => simp at h
  | cons y ys ih =>
    cases k with
    | zero => exact .inl (.inl ⟨rfl,rfl⟩)
    | succ k => exact .inr (ih y k (by simpa using h))

omit [DecidableEq V] in
private theorem closing (x y : V) (xs : List V) :
    path x (xs++[y]) ((x::xs).getLast (by simp)) y := by
  induction xs generalizing x with
  | nil => exact .inl (.inl ⟨rfl,rfl⟩)
  | cons y' rest ih => exact .inr (ih y')

omit [DecidableEq V] in
theorem named_step (vs : Fin (B+1) → V) (i : Fin (B+1)) :
    contour (List.ofFn vs) (vs i) (vs ⟨succIndex B i.val,by unfold succIndex; split <;> omega⟩) := by
  let xs := List.ofFn vs
  have len : xs.length=B+1 := List.length_ofFn
  have each (k : Fin (B+1)) : xs[k.val]=vs k := by simp only [xs,List.getElem_ofFn]
  cases eq : xs with
  | nil => simp [eq] at len
  | cons x rest =>
    have sz : rest.length=B := by simp [eq] at len; omega
    change contour xs _ _
    rw [eq]
    change path x (rest++[x]) _ _
    by_cases last : i.val=B
    · have a := closing x x rest
      have first := each 0
      have final := each i
      simp only [eq] at first final
      have e : (x::rest).getLast (by simp)=vs i := by
        rw [List.getLast_eq_getElem]
        simpa [last,sz] using final
      rw [e] at a
      simpa [succIndex,last,←first] using a
    · have hit := extend (step_path x rest i.val (by omega)) [x]
      have a := each i
      let j : Fin (B+1) := ⟨i.val+1,by omega⟩
      have b := each j
      simp only [eq] at a b
      change rest[i.val]=vs j at b
      rw [a,b] at hit
      simpa [succIndex,last,j] using hit

omit [DecidableEq V] in
theorem symmetric {x : V} {l : List V} {a b : V} (h : path x l a b) : path x l b a := by
  induction l generalizing x with
  | nil => exact h.elim
  | cons y ys ih =>
    rcases h with (⟨u,v⟩|⟨u,v⟩)|h
    · exact .inl (.inr ⟨v,u⟩)
    · exact .inl (.inl ⟨v,u⟩)
    · exact .inr (ih h)

def prevIndex (B i : ℕ) := if i=0 then B else i-1

theorem charts {a b : V} {M : Mesh V} {R active outer} (D : Disk a b R active outer M)
    (vs : Fin (B+1) → V) (eq : outer=List.ofFn vs) (size : 2≤B) (i : Fin (B+1)) :
    let l : Fin (B+1) := ⟨prevIndex B i,by unfold prevIndex; split <;> omega⟩
    let r : Fin (B+1) := ⟨succIndex B i,by unfold succIndex; split <;> omega⟩
    GridDiskFan.Exterior (triangles M.faces) (vs i) (filtered R active (vs i)) (vs l) (vs r) := by
  intro l r
  have inj : Function.Injective vs := List.nodup_ofFn.mp (eq ▸ D.contourSimple)
  have neq : l≠r := by intro same; have h := congrArg Fin.val same; dsimp [l,r,prevIndex,succIndex] at h; split_ifs at h <;> omega
  have back := named_step vs l
  have prev : (⟨succIndex B l.val,by unfold succIndex; split <;> omega⟩ : Fin (B+1))=i := by
    apply Fin.ext; dsimp [l,prevIndex,succIndex]; split_ifs <;> omega
  rw [prev] at back
  apply D.border _ (eq ▸ List.mem_ofFn.mpr ⟨i,rfl⟩) _ _ (fun e => neq (inj e))
  · rw [eq]
    cases h : List.ofFn vs with
    | nil => rw [h] at back; exact back.elim
    | cons x xs => rw [h] at back; exact symmetric back
  · simpa [eq,r] using named_step vs i

end MostLikelyDelaunay.GridDiskCyclicIndex
