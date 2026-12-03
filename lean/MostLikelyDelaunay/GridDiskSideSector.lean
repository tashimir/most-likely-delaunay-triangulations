-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPhysicalFill

namespace MostLikelyDelaunay.GridDiskMeshGraph
open GridDiskPeel GridDiskStars GridDiskFan GridDiskWalkColours GridDiskBoundaryCut
variable {V : Type} [DecidableEq V] {M : Mesh V}

theorem side_sector {a b : V} {R active outer} (D : Disk a b R active outer M)
    (u : Vertex M) (l r : V) (before after : Edge M)
    (prev : before.val={u.val,l}) (next : after.val={u.val,r})
    (chart : Exterior (triangles M.faces) u.val (filtered R active u.val) l r) :
    ∃ x y ls,SideOf (physicalSides M) before none x ∧ Flanks (physicalSides M) x ls y ∧
      ∀ e,e∈ls ↔ e∈(data M).star u ∧ e≠before ∧ e≠after := by
  let ns := filtered R active u.val
  have simple := D.stars u.val
  have nl : u.val∉ns := fun h => no_loop M _ ((D.edges _ _).1 h)
  obtain ⟨mid,sc,start,_,walk⟩ := chart_flanks M.faceSize nl simple chart
  have members (w : V) : w∈ns ↔ w∈l::(mid++[r]) := by
    rcases sc with sc|sc
    · exact sector_members sc w
    · simpa [ns] using sector_members sc w
  have sp := sc.elim (fun f => sector_simple f simple) (fun b => sector_simple b (by simpa using simple))
  have notL := (List.nodup_cons.mp sp).1
  have notR : r∉mid := fun hr => (List.nodup_append.mp (List.nodup_cons.mp sp).2).2.2 _ hr _ List.mem_cons_self rfl
  have valid (w : V) (hw : w∈mid) : graph M.edges u.val w :=
    (D.edges _ _).1 ((members w).2 (.tail _ (List.mem_append_left _ hw)))
  let ls := spokes u.val mid valid
  have sl : ls.map Subtype.val=mid.map (fun w => {u.val,w}) := spokes_map ..
  refine ⟨_,_,ls,?_,lift_flanks M (sl ▸ walk),?_⟩
  · dsimp only [SideOf,physicalSides,restrictFace]
    rw [prev]
    rcases start with eq|eq
    · exact .inl (by simp [eq])
    · exact .inr (by simp [eq])
  · intro e
    change e∈spokes u.val mid valid ↔ e∈(Finset.univ.filter (fun f : Edge M => u.val∈f.val)).toList ∧ _
    rw [spokes_member,Finset.mem_toList,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,h⟩
      have ne : x≠u.val := fun eq => no_loop M _ (eq ▸ valid x hx)
      refine ⟨by simp [h],fun eq => notL (List.mem_append_left _ ?_),fun eq => notR ?_⟩
      · rwa [←pair_second ne (h.symm.trans ((congrArg Subtype.val eq).trans prev))]
      · rwa [←pair_second ne (h.symm.trans ((congrArg Subtype.val eq).trans next))]
    · rintro ⟨incident,lo,hi⟩
      have star : e∈(data M).star u := by
        change e∈(Finset.univ.filter (fun f : Edge M => u.val∈f.val)).toList
        simpa using incident
      have perm := star_order D u (List.Perm.refl ns)
      obtain ⟨w,hw,eq⟩ := (spokes_member ..).1 (perm.mem_iff.1 star)
      have wl : w≠l := fun h => lo (Subtype.ext (eq.trans (h ▸ prev.symm)))
      have wr : w≠r := fun h => hi (Subtype.ext (eq.trans (h ▸ next.symm)))
      exact ⟨w,by simpa [wl,wr] using (members w).1 hw,eq⟩
end MostLikelyDelaunay.GridDiskMeshGraph
