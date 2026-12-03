-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskResidualMesh
import MostLikelyDelaunay.GridDiskFanOrder

namespace MostLikelyDelaunay.GridDiskFan

open GridDiskStars
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem align (front back mid : List V) (l r : V) (eq : back++front=l::(mid++[r])) :
    Sector l r (front++back) mid := by
  cases back with
  | nil =>
    have data : front=l::(mid++[r]) := eq
    exact ⟨[],mid++[r],by simp [data],by simp⟩
  | cons x xs =>
    obtain ⟨h,tail⟩ := List.cons.inj eq
    subst x; exact ⟨front,xs,rfl,tail⟩

omit [DecidableEq V] in
private theorem last_side (a : V) (xs : List V) (y z : V) (u v : V) :
    path a (xs++y::[z]) u v ↔ path a (xs++[y]) u v ∨ side y z u v := by
  induction xs generalizing a with
  | nil => simp [path]
  | cons w ws ih => simp only [List.cons_append,path,ih,or_assoc]

omit [DecidableEq V] in
theorem reverse_path (l r : V) (xs : List V) (u v : V) :
    path l (xs++[r]) u v ↔ path r (xs.reverse++[l]) u v := by
  induction xs generalizing l with
  | nil => simp [path,side,or_comm]
  | cons y ys ih =>
    change side l y u v ∨ path y (ys++[r]) u v ↔ _
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [last_side r ys.reverse y l u v,ih]
    simp [side,or_comm]

theorem exposed_link {T : Faces V} (v z l r : V) (front back : List V)
    (alive : v≠z) (simple : (front++z::back).Nodup) (distinct : l≠r)
    (old : Link T v (ring z (back++front))) (atL : T v z l) (atR : T v z r) :
    let active := (front++z::back).filter (fun x => decide (x≠z))
    ∃ mid, (Sector l r active mid ∨ Sector l r active.reverse mid) ∧
      Link (erase T z) v (path l (mid++[r])) := by
  have sp := List.nodup_append.mp simple
  have n1 : z∉front := fun e => sp.2.2 _ e _ List.mem_cons_self rfl
  have n2 := (List.nodup_cons.mp sp.2.1).1
  have clear (xs : List V) (away : z∉xs) : xs.filter (fun x => decide (x≠z))=xs :=
    List.filter_eq_self.mpr (fun a ha => decide_eq_true (fun eq => away (eq ▸ ha)))
  simp only [List.filter_append,List.filter_cons,ne_self_iff_false,decide_false,Bool.false_eq_true,ite_false,
    clear front n1,clear back n2]
  have clean : z∉back++front := by simpa using And.intro n2 n1
  have L := (old _ _).1 atL; have R := (old _ _).1 atR
  cases h : back++front with
  | nil =>
    rw [h] at L R
    exact (distinct ((show l=z by simpa [ring,path,side] using L).trans (show r=z by simpa [ring,path,side] using R).symm)).elim
  | cons first rest =>
    cases hr : rest.reverse with
    | nil =>
      obtain rfl : rest=[] := by simpa using hr
      rw [h] at L R clean
      have ne : z≠first := fun e => clean (by simp [e])
      have lf : l=first := by simpa [ring,path,side,ne] using L
      have rf : r=first := by simpa [ring,path,side,ne] using R
      exact (distinct (lf.trans rf.symm)).elim
    | cons last rs =>
      let mid := rs.reverse
      have ends : rest=mid++[last] := by simpa [mid] using congrArg List.reverse hr
      have eq : back++front=first::(mid++[last]) := h.trans (congrArg _ ends)
      have orientation := align front back mid first last eq
      have revEq : front.reverse++back.reverse=last::(mid.reverse++[first]) := by simpa using congrArg List.reverse eq
      have opposite : Sector last first (front++back).reverse mid.reverse := by
        rw [List.reverse_append]; exact align _ _ _ _ _ revEq
      rw [eq] at old L R clean
      have fresh := open_interior alive clean old
      rcases end_neighbour clean L with a|a <;> rcases end_neighbour clean R with b|b
      · exact (distinct (a.trans b.symm)).elim
      · subst l; subst r; exact ⟨mid,Or.inl orientation,fresh⟩
      · subst l; subst r
        exact ⟨mid.reverse,Or.inr opposite,fun u v => (fresh u v).trans (reverse_path _ _ _ _ _)⟩
      · exact (distinct (a.trans b.symm)).elim

end MostLikelyDelaunay.GridDiskFan
