-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarRelabel
import MostLikelyDelaunay.GridDiskPeelState

namespace MostLikelyDelaunay.GridCollarInitialState
open GridDiskStars GridDiskPeel GridDiskFan

variable {V : Type} [DecidableEq V]

theorem triangle_disk (K : Mesh V) (whole : Finset (Finset V)) (R : V → List V)
    (active : List V) (a c b : V) (ac : a≠c) (ab : a≠b) (cb : c≠b)
    (nodup : active.Nodup) (present : ∀ u,u∈active ↔ u∈K.vertices)
    (includes : ∀ u∈({a,c,b}:Finset V),u∈active)
    (face : ({a,c,b}:Finset V)∈whole) (punctured : K.faces=whole.erase {a,c,b})
    (sides : ∀ u∈({a,c,b}:Finset V),∀ v∈({a,c,b}:Finset V),u≠v → graph K.edges u v)
    (rows : ∀ u∈active,(R u).Nodup ∧ 3≤(R u).length ∧
      (∀ v,v∈R u ↔ graph K.edges u v) ∧ Interior (triangles whole) u (R u)) :
    Disk a b R active [a,c,b] K := by
  have live (u) (hu : u∈active) : filtered R active u=R u := by
    simp only [filtered,hu,ite_true]
    apply List.filter_eq_self.mpr
    intro v mem
    apply decide_eq_true
    exact (present _).2 (K.edgeVerts _ (((rows u hu).2.2.1 _).1 mem) (by simp))
  have count (u v) (h : contour [a,c,b] u v) :
      u∈({a,c,b}:Finset V) ∧ v∈({a,c,b}:Finset V) ∧ u≠v := by
    simp [contour,ring,path,side] at h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    grind
  refine ⟨ab,⟨[c],rfl⟩,nodup,present,by simp [ac,ab,cb],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    exact includes _ (by simpa using hu)
  · intro u v h
    obtain ⟨uu,vv,ne⟩ := count u v h
    exact sides _ uu _ vv ne
  · intro u
    by_cases hu : u∈active
    · rw [live _ hu]; exact (rows _ hu).1
    · simp [filtered,hu]
  · intro u v
    by_cases hu : u∈active
    · rw [live _ hu]; exact (rows _ hu).2.2.1 _
    · simp only [filtered,hu,ite_false,List.not_mem_nil,false_iff]
      intro h
      exact hu ((present _).2 (K.edgeVerts _ h (by simp)))
  · intro u hu l r lr left right
    have ul := count u l left
    have ur := count u r right
    have id : ({u,l,r}:Finset V)={a,c,b} := by
      have ineq : ({u,l,r}:Finset V)⊆{a,c,b} := by
        intro q h
        rcases Finset.mem_insert.mp h with e|mem
        · exact e ▸ ul.1
        · rcases Finset.mem_insert.mp mem with e|e
          · exact e ▸ ul.2.1
          · exact (Finset.mem_singleton.mp e) ▸ ur.2.1
      apply Finset.eq_of_subset_of_card_le ineq
      simp [ul.2.2,ur.2.2,lr,ac,ab,cb]
    have htri : triangles whole u l r := by change {u,l,r}∈whole; rwa [id]
    have valid := includes _ ul.1
    have row := rows _ valid
    rw [live _ valid,punctured,←id]
    exact GridCollarBoundary.puncture ul.2.2 ur.2.2 lr row.1 row.2.1 row.2.2.2 htri
  · intro u hu away
    have off : u∉({a,c,b}:Finset V) := by simpa using away
    rw [live _ hu,punctured]
    exact GridCollarBoundary.interior off (rows _ hu).2.2.2
  · intro u hu _
    rw [live _ hu]
    exact (rows _ hu).2.1
  · simp

end MostLikelyDelaunay.GridCollarInitialState
