-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskDualSides

namespace MostLikelyDelaunay.GridDiskStars
open GridDiskFan

variable {V : Type} [DecidableEq V] {F : Finset (Finset V)}

theorem one_incident {u v x : V} (uv : u≠v) (triple : ∀ t∈F,t.card=3)
    (link : ∀ w,triangles F u v w ↔ w=x) : (onEdge F {u,v}).card=1 := by
  have eq : onEdge F {u,v}={triangleID u v x} := by
    ext f; rw [onEdge_iff uv triple,Finset.mem_singleton]
    constructor
    · rintro ⟨w,hw,h⟩; rwa [(link w).1 hw] at h
    · exact fun h => ⟨x,(link x).2 rfl,h⟩
  simp [eq]

theorem atMost_two_incident {u v a b : V} (uv : u≠v) (triple : ∀ t∈F,t.card=3)
    (link : ∀ w,triangles F u v w → w=a ∨ w=b) : (onEdge F {u,v}).card≤2 := by
  have sub : onEdge F {u,v} ⊆ {triangleID u v a,triangleID u v b} := by
    intro f hf
    obtain ⟨w,hw,rfl⟩ := (onEdge_iff uv triple).1 hf
    rcases link w hw with rfl|rfl <;> simp
  exact (Finset.card_le_card sub).trans (Finset.card_le_two)

theorem boundary_incidence {u l r : V} {ns : List V} (ul : u≠l)
    (triple : ∀ t∈F,t.card=3) (chart : Exterior (triangles F) u ns l r)
    (sp : ns.Nodup) : (onEdge F {u,l}).card=1 := by
  obtain ⟨mid,h,face⟩ := chart
  have simple := h.elim (fun f => sector_simple f sp) (fun b => sector_simple b (by simpa using sp))
  exact one_incident ul triple (fun w => (face l w).trans (from_start simple w))

theorem star_incidence {u v l r : V} {ns : List V} (uv : u≠v)
    (triple : ∀ t∈F,t.card=3) (chart : Exterior (triangles F) u ns l r)
    (sp : ns.Nodup) (member : v∈ns) : (onEdge F {u,v}).card≤2 := by
  obtain ⟨mid,h,face⟩ := chart
  have simple := h.elim (fun f => sector_simple f sp) (fun b => sector_simple b (by simpa using sp))
  have inside : v∈l::(mid++[r]) := h.elim (fun f => (sector_members f v).1 member)
    (fun b => (sector_members b v).1 (List.mem_reverse.mpr member))
  by_cases vl : v=l
  · subst v; rw [one_incident uv triple (fun w => (face l w).trans (from_start simple w))]; decide
  by_cases vr : v=r
  · subst v; rw [one_incident uv triple (fun w => (face r w).trans (from_end simple w))]; decide
  have mem : v∈mid := by simpa [vl,vr] using inside
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp mem
  exact atMost_two_incident uv triple (fun w t => (opposite_internal simple).2 w |>.1 ((face v w).1 t))

end MostLikelyDelaunay.GridDiskStars
