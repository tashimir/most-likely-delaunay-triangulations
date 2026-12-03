-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPeelState

namespace MostLikelyDelaunay.GridDiskPeel
open GridContourPeeling GridDiskFan GridDiskStars BitGridInputBoundary
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem new_poles {c : Cut V} {a b : V} (p : ∃ mid,c.old=a::(mid++[b])) :
    ∃ mid,c.new=a::(mid++[b]) := by
  obtain ⟨mid,h⟩ := p
  obtain ⟨pre,l,z,r,after,ms⟩ := c
  have head := congrArg List.head? h
  have last := congrArg List.getLast? h
  change (pre++l::z::r::after).head?=_ at head
  change (pre++l::z::r::after).getLast?=_ at last
  change ∃ mid,pre++l::(ms++r::after)=a::(mid++[b])
  have a' : (pre++l::(ms++r::after)).head?=some a := by
    cases pre <;> simpa using head
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp a'
  have lastOld : (pre++l::z::r::after).getLast?=some b := by
    calc
      _ = (a::(mid++[b])).getLast? := last
      _ = ((a::mid)++[b]).getLast? := rfl
      _ = some b := by rw [List.getLast?_append]; rfl
  have fix (ys : List V) (x : V) (xs : List V) : (ys++x::xs).getLast?=(x::xs).getLast? := by
    have h : (x::xs).getLast?≠none := by simp
    rw [List.getLast?_append]
    cases t : (x::xs).getLast? with
    | none => exact (h t).elim
    | some v => rfl
  have endEq : (pre++l::(ms++r::after)).getLast?=some b := by
    calc
      _ = (r::after).getLast? := by simpa only [List.append_assoc,List.cons_append] using fix (pre++l::ms) r after
      _ = _ := by
        have t : (pre++[l,z]++r::after).getLast?=some b := by simpa only [List.append_assoc,List.cons_append,List.nil_append] using lastOld
        exact (fix (pre++[l,z]) r after).symm.trans t
  have long : 2≤(pre++l::(ms++r::after)).length := by simp; omega
  rw [eq] at long endEq ⊢
  cases tail with
  | nil => simp at long
  | cons x xs =>
    obtain ⟨rest,out⟩ := List.getLast?_eq_some_iff.mp (show (x::xs).getLast?=some b by simpa using endEq)
    exact ⟨rest,congrArg (a::·) out⟩

theorem erase_list (z : V) {xs : List V} (h : xs.Nodup) : xs.erase z=without z xs := by
  rw [List.Nodup.erase_eq_filter h]
  apply List.filter_congr
  intro v _
  by_cases eq : v=z <;> simp [eq]

theorem erase_active {active : List V} (h : active.Nodup) (z v : V) :
    v∈active.erase z ↔ v∈active ∧ v≠z := by rw [erase_list z h]; simp [without]

theorem filtered_erase {active : List V} (h : active.Nodup) (R : V → List V) {z v : V} (vz : v≠z) :
    filtered R (active.erase z) v = without z (filtered R active v) := by
  by_cases alive : v∈active
  · have hv := (erase_active h z v).2 ⟨alive,vz⟩
    simp only [filtered,hv,alive,ite_true,without,List.filter_filter]
    apply List.filter_congr
    intro w _
    by_cases q : w∈active <;> by_cases r : w=z <;> simp [erase_active h,q,r]
  · simp [filtered,alive,erase_active h,without]

theorem ternary_base {R : V→List V} {M : Mesh V} {active : List V} {a z b : V}
    (D : Disk a b R active [a,z,b] M)
    (Z : ∀ w,graph M.edges z w ↔ w∈[a,b])
    (tri : triangles M.faces z b a) :
    ∀ w∈active.erase z,w=a ∨ w=b := by
  have simple := D.contourSimple
  have az : a≠z := fun e => (List.nodup_cons.mp simple).1 (by simp [e])
  have bz : b≠z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp simple).2).1 (by simp [e])
  have coord (i j k : V) : triangles M.faces i j k ↔ triangles M.faces j k i := by
    simp only [triangles,Finset.insert_comm i j,Finset.pair_comm i k]
  have around (i j : V) : contour [a,z,b] i j ↔
      side a z i j ∨ side z b i j ∨ side b a i j := by simp [contour,ring,path]
  obtain ⟨As,aorder,atA⟩ := D.border a (by simp) z b bz.symm
    ((around ..).2 (.inl (.inl ⟨rfl,rfl⟩))) ((around ..).2 (.inr (.inr (.inr ⟨rfl,rfl⟩))))
  obtain ⟨Bs,border,atB⟩ := D.border b (by simp) a z az
    ((around ..).2 (.inr (.inr (.inl ⟨rfl,rfl⟩)))) ((around ..).2 (.inr (.inl (.inr ⟨rfl,rfl⟩))))
  have spec {v l r : V} {xs : List V}
      (order : Sector l r (filtered R active v) xs ∨ Sector l r (filtered R active v).reverse xs) :
      (l::(xs++[r])).Nodup ∧ ∀ x,graph M.edges v x → x∈l::(xs++[r]) := by
    obtain f|t := order
    · exact ⟨sector_simple f (D.stars _),fun x h => (sector_members f x).1 ((D.edges _ _).2 h)⟩
    · exact ⟨sector_simple t (by simpa using D.stars v),
        fun x h => (sector_members t _).1 (List.mem_reverse.mpr ((D.edges _ _).2 h))⟩
  intro w hw
  have mem := (erase_active D.labels ..).1 hw
  apply triangle_is_terminal (graph M.edges) (triangles M.faces) a z b As Bs coord tri atA atB
    (spec aorder).1 (spec border).1 (spec aorder).2 (spec border).2 _ _ mem.2
  · exact fun x e => by simpa using (Z x).1 e
  · exact M.connected _ ((D.vertices _).1 (D.included _ (by simp))) _ ((D.vertices _).1 mem.1)

end MostLikelyDelaunay.GridDiskPeel
