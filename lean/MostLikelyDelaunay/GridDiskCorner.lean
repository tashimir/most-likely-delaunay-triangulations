-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskFan
import MostLikelyDelaunay.BitGridInputBoundary

namespace MostLikelyDelaunay.GridDiskFan

open GridContourPeeling

variable {V : Type} [DecidableEq V]

def consecutive (r l : V) (ns : List V) :=
  (∃ a b : List V, ns=a++r::l::b) ∨ ∃ m : List V, ns=l::(m++[r])

omit [DecidableEq V] in
theorem interior_sector {l r : V} {ns : List V} (h : consecutive r l ns) :
    ∃ mid, Sector l r ns mid := by
  rcases h with ⟨a,b,rfl⟩|⟨m,rfl⟩
  · exact ⟨b++a,a++[r],b,by simp,by simp⟩
  · exact ⟨m,[],m++[r],by simp,by simp⟩

omit [DecidableEq V] in
theorem sector_simple {l r : V} {ns mid : List V} (h : Sector l r ns mid) (sp : ns.Nodup) :
    (l::(mid++[r])).Nodup := by
  obtain ⟨b,a,rfl,fan⟩ := h
  have rotated : ((l::a)++b).Nodup := (List.perm_append_comm.nodup_iff).1 sp
  simpa only [List.cons_append,fan] using rotated

theorem corner_accepted (s : Frame V) (ns : List V) (sp : ns.Nodup)
    (corner : consecutive s.right s.left ns ∨ consecutive s.right s.left ns.reverse)
    (noChord : ∀ u∈s.outline, u∈ns → u=s.left ∨ u=s.right) :
    ∃ mid, candidate s ns=some mid := by
  have applySector (order : List V) (mem : ∀ x, x∈ns ↔ x∈order) (os : order.Nodup)
      (localCorner : consecutive s.right s.left order) :
      ∃ mid, Sector s.left s.right order mid ∧ mid.Nodup ∧ ∀ u∈mid,u∉s.outline := by
    obtain ⟨mid,sector⟩ := interior_sector localCorner
    have shape := sector_simple sector os
    have all (u) := (mem u).trans (sector_members sector u)
    have fresh := BitGridInputBoundary.fresh_fan (adjacent:=fun u => u∈ns) shape
      (fun u hu => (all u).2 (List.mem_cons_of_mem _ (List.mem_append_left _ hu))) noChord
    exact ⟨mid,sector,(List.nodup_append.mp (List.nodup_cons.mp shape).2).1,fresh⟩
  rcases corner with f|r
  · obtain ⟨mid,h,d,fresh⟩ := applySector ns (fun _ => Iff.rfl) sp f
    exact candidate_sector sp d fresh (Or.inl h)
  · obtain ⟨mid,h,d,fresh⟩ := applySector ns.reverse (fun _ => List.mem_reverse.symm) (by simpa using sp) r
    exact candidate_sector sp d fresh (Or.inr h)

end MostLikelyDelaunay.GridDiskFan
