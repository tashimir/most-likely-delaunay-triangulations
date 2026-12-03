-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPeelEnds

namespace MostLikelyDelaunay.GridDiskPeel
open GridDiskStars GridDiskFan BitGridInputBoundary
variable {V : Type} [DecidableEq V] {R : V→List V} {active : List V} {M : Mesh V} {a b : V} {c : Cut V}

omit [DecidableEq V] in
private theorem contour_members {ls : List V} {u v : V} (h : contour ls u v) : u∈ls ∧ v∈ls := by
  cases ls with
  | nil => exact h.elim
  | cons x xs =>
    obtain ⟨hu,hv⟩ := endpoints h
    simp only [List.mem_cons,List.mem_append] at *
    tauto

private theorem terminal_after (D : Disk a b R active c.old M)
    (F : c.Fan (triangles M.faces) (filtered R active))
    (h : c.new=[a,b]) : ∀ w∈active.erase c.z,w=a ∨ w=b := by
  obtain ⟨pre,l,z,r,s,mid⟩ := c
  have sz := congrArg List.length h
  simp [Cut.new] at sz
  have p : pre.length=0 := by omega
  have m : mid.length=0 := by omega
  have e : s.length=0 := by omega
  rw [List.length_eq_zero_iff] at p m e
  subst pre; subst mid; subst s
  simp [Cut.new] at h
  obtain ⟨rfl,rfl⟩ := h
  apply ternary_base D
  · intro w; exact (D.edges z w).symm.trans (F.forward w)
  · exact (F.link _ _).2 (.inl (.inr ⟨rfl,rfl⟩))

theorem successor (D : Disk a b R active c.old M)
    (F : c.Fan (triangles M.faces) (filtered R active)) :
    ∃ M' : Mesh V, Disk a b R (active.erase c.z) c.new M' ∧
      ∀ u v,graph M'.edges u v ↔ avoid (graph M.edges) c.z u v := by
  have za : c.z∈active := D.included _ (by simp [Cut.old])
  have nb (v) : graph M.edges c.z v ↔ v∈c.around := (D.edges ..).symm.trans (F.forward v)
  have away : c.z∉c.around := fun h => no_loop M _ ((nb _).2 h)
  let rem := erase_ear M c.z c.l (c.mid++[c.r]) ((D.vertices _).1 za) nb F.fanNodup away F.link
  have restr (u v) : graph rem.edges u v ↔ avoid (graph M.edges) c.z u v := erase_graph ..
  have tr : triangles rem.faces=erase (triangles M.faces) c.z := by
    funext x y z; exact propext (erase_triangles ..)
  have present (v) (h : v∈c.new) : v∈active ∧ v≠c.z := by
    have old := F.oldNodup
    have p := (List.nodup_append.mp old).2.2
    have s := (List.nodup_cons.mp (List.nodup_append.mp old).2.1).2
    have hr := (List.nodup_cons.mp s).1
    by_cases around : v∈c.around
    · exact ⟨(D.vertices _).2 (M.edgeVerts _ ((nb _).2 around) (by simp)),fun e => away (e ▸ around)⟩
    · simp only [Cut.new,List.mem_append,List.mem_cons] at h
      simp only [Cut.around,List.mem_cons,List.mem_append] at around
      have hv : v∈c.before ∨ v∈c.after := by tauto
      refine ⟨D.included _ (by simp only [Cut.old,List.mem_append,List.mem_cons]; tauto),?_⟩
      rintro rfl
      rcases hv with hx|hx
      · exact p _ hx _ (by simp) rfl
      · exact hr (.tail _ hx)
  have live (v) (h : v∈c.new) := (erase_active D.labels ..).2 (present _ h)
  have edges (u v) : v∈filtered R (active.erase c.z) u ↔ graph rem.edges u v := by
    rw [restr]
    by_cases q : u=c.z
    · subst u; simp [filtered,erase_active D.labels,avoid]
    · rw [filtered_erase D.labels R q]; simp [without,D.edges,avoid,q]
  refine ⟨rem,?_,restr⟩
  refine ⟨D.poles,new_poles D.boundary,D.labels.erase _,?_,?_,live,?_,?_,edges,?_,?_,?_,terminal_after D F⟩
  · intro v; change _ ↔ v∈M.vertices.erase c.z
    simp [erase_active D.labels,D.vertices,and_comm]
  · apply splice_simple F.oldNodup _ F.newEntries
    exact (List.nodup_append.mp (List.nodup_cons.mp F.fanNodup).2).1
  · intro u v h
    obtain ⟨hu,hv⟩ := contour_members h
    apply (restr ..).2
    refine ⟨?_,(present _ hu).2,(present _ hv).2⟩
    rcases (boundary_paths ..).1 h with fan|old
    · have tri := (F.link _ _).2 fan
      apply M.closed _ tri u (by simp) v (by simp)
      rintro rfl
      have t := M.faceSize _ tri
      have low := Finset.card_insert_le c.z ({u} : Finset V)
      simp only [Finset.card_singleton] at low
      change ({c.z,u,u} : Finset V).card=3 at t
      simp only [Finset.insert_eq_self.mpr (Finset.mem_singleton_self _)] at t
      omega
    · exact D.contourEdges _ _ ((boundary_paths c.before c.l [c.z] c.r c.after u v).2 (.inr old))
  · intro v
    by_cases vz : v=c.z
    · subst v; simp [filtered,erase_active D.labels]
    · rw [filtered_erase D.labels R vz]; exact (D.stars v).filter _
  · intro v hv l r lr hl hr
    rw [tr,filtered_erase D.labels R (present _ hv).2]
    exact Cut.all_boundary_charts F active (fun v h => (present v h).1) D.border D.inner _ hv _ _ lr hl hr
  · intro v hv n
    rw [tr,filtered_erase D.labels R ((erase_active D.labels ..).1 hv).2]
    exact Cut.all_interior_charts F active D.inner v (erase_list c.z D.labels ▸ hv) n
  · intro v hv out
    obtain ⟨alive,vz⟩ := (erase_active D.labels ..).1 hv
    have notOld : v∉c.old := by
      simp only [Cut.old,Cut.new,List.mem_append,List.mem_cons] at out ⊢
      tauto
    have no : c.z∉filtered R active v := by
      intro h
      have mem := (F.forward v).1 (F.symmetric _ _ h)
      apply out
      simp only [Cut.around,Cut.new,List.mem_cons,List.mem_append] at *
      tauto
    rw [filtered_erase D.labels R vz,without_of_absent no]; exact D.innerDegree v alive notOld

end MostLikelyDelaunay.GridDiskPeel
