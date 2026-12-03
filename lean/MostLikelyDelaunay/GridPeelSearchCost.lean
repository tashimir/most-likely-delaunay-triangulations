-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskNoCross
import MostLikelyDelaunay.BitArithmeticWords

namespace MostLikelyDelaunay.GridPeelSearchCost
open GridDiskPeel GridDiskStars GridContourPeeling GridDiskFan BitArithmeticWords

variable {V : Type} [DecidableEq V]

def first {α β : Type} (f : α→Option β) : List α→Meter (Option β)
  | [] => ⟨none,0⟩
  | x::xs =>
    match f x with
    | some v => ⟨some v,1⟩
    | none => let r := first f xs; ⟨r.val,r.cost+1⟩

theorem first_exact {α β : Type} (f : α→Option β) (xs : List α) :
    (first f xs).val=xs.findSome? f ∧ (first f xs).cost≤xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    cases eq : f x with
    | none => simp only [first,eq,List.findSome?_cons,List.length_cons,ih.1]; exact ⟨trivial,by omega⟩
    | some val => simp [first,eq]

omit [DecidableEq V] in
theorem frames_count (pre xs : List V) : (framesFrom pre xs).length=xs.length-2 := by
  induction pre,xs using framesFrom.induct with
  | case1 pre a v b rest ih =>
    change (framesFrom (pre++[a]) (v::b::rest)).length+1=_
    rw [ih]; simp
  | case2 xs pre stop =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y xs =>
        cases xs with
        | nil => rfl
        | cons z zs => exact (stop x y z zs rfl).elim

def search (R : V→List V) (active outer : List V) :=
  first (fun s => (candidate s ((R s.centre).filter (fun w => decide (w∈active)))).map (fun mid => (s,mid)))
    (framesFrom [] outer)

theorem search_exact (R : V→List V) (active outer : List V) :
    (search R active outer).val=scan (fun v => (R v).filter (fun w => decide (w∈active))) outer ∧
    (search R active outer).cost≤outer.length-2 := by
  obtain ⟨eq,bound⟩ := first_exact (fun s => (candidate s ((R s.centre).filter (fun w => decide (w∈active)))).map (fun mid => (s,mid))) (framesFrom [] outer)
  exact ⟨eq,by rwa [frames_count] at bound⟩

def calls (a b : V) (R : V→List V) : ℕ→List V→List V→ℕ
  | 0,_,_ => 0
  | k+1,active,outer =>
    if outer=[a,b] then 0 else
      let p := search R active outer
      match p.val with
      | none => p.cost
      | some (s,mid) => p.cost + calls a b R k (active.erase s.centre) ((cut s mid).new)

theorem disk_calls {a b : V} {R active outer} {M : Mesh V} (D : Disk a b R active outer M)
    (fuel : ℕ) : calls a b R fuel active outer≤active.length*active.length := by
  induction fuel generalizing active outer M with
  | zero => simp [calls]
  | succ k ih =>
    by_cases ends : outer=[a,b]
    · simp [calls,ends]
    · obtain ⟨s,mid,chosen⟩ := scan_total D (disk_noncrossing a b R) ends
      obtain ⟨member,valid⟩ := scan_selected chosen
      have alive := frame_present_active D member
      have form : s.outline=outer := by simpa using frames_sound [] outer member
      have old : (cut s mid).old=outer := (before_eq ..).trans form
      obtain ⟨N,after,_⟩ := successor (old.symm ▸ D) (selected_fan D form valid)
      have next := ih after
      have size : outer.length≤active.length := List.Subperm.length_le (D.contourSimple.subperm D.included)
      have ⟨read,bound⟩ := search_exact R active outer
      have success := read.trans ((scan_ungated D).trans chosen)
      simp only [calls,ends,ite_false,success]
      have less : (active.erase s.centre).length+1=active.length := by
        rw [List.length_erase_of_mem alive]
        have := List.length_pos_of_mem alive
        omega
      have q : (search R active outer).cost≤active.length := by omega
      change calls a b R k (active.erase s.centre) (cut s mid).new≤(active.erase s.centre).length*(active.erase s.centre).length at next
      nlinarith [next,q,congrArg (fun n => n*n) less]

end MostLikelyDelaunay.GridPeelSearchCost
