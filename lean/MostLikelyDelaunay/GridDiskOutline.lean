-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskCharts

namespace MostLikelyDelaunay.GridDiskStars

variable {V : Type}

def contour : List V → V → V → Prop
  | [] => fun _ _ => False
  | x::xs => ring x xs

theorem boundary_paths (before : List V) (l : V) (mid : List V) (r : V) (after : List V) (u v : V) :
    contour (before++l::(mid++r::after)) u v ↔
      path l (mid++[r]) u v ∨ path r ((after++before)++[l]) u v := by
  cases before with
  | nil =>
    change ring l (mid++r::after) u v ↔ _
    simpa [ring,List.append_assoc] using cut_path l mid r (after++[l]) u v
  | cons a xs =>
    change ring a (xs++l::(mid++r::after)) u v ↔ _
    rw [rotate_ring a l]
    simpa [ring,List.append_assoc] using cut_path l mid r (after++a::(xs++[l])) u v

theorem unchanged_boundary {l z r v : V} {p m s : List V}
    (vl : v≠l) (vr : v≠r) (vz : v≠z) (inside : v∉m) (w : V) :
    contour (p++l::(m++r::s)) v w ↔ contour (p++l::z::r::s) v w := by
  rw [boundary_paths,show p++l::z::r::s=p++l::([z]++r::s) from rfl,boundary_paths]
  have new : ¬path l (m++[r]) v w := by
    intro h; have bad := (endpoints h).1; simp [vl,vr,inside] at bad
  have old : ¬path l ([z]++[r]) v w := by
    intro h; have bad := (endpoints h).1; simp [vl,vr,vz] at bad
  tauto

theorem from_start {l r : V} {xs : List V} (simplicity : (l::(xs++[r])).Nodup) (v : V) :
    path l (xs++[r]) l v ↔ v=xs.headD r := by
  have away := (List.nodup_cons.mp simplicity).1
  cases xs with
  | nil =>
    have distinct : l≠r := fun e => away (e ▸ List.mem_cons_self)
    simp [path,side,distinct]
  | cons x rest =>
    have distinct : l≠x := fun e => away (e ▸ List.mem_cons_self)
    have notIn : ¬path x (rest++[r]) l v := fun h => away (endpoints h).1
    simp [path,side,distinct,notIn]

theorem from_end {l r : V} {xs : List V} (simple : (l::(xs++[r])).Nodup) (v : V) :
    path l (xs++[r]) r v ↔ v=xs.reverse.headD l := by
  rw [GridDiskFan.reverse_path]

  apply from_start
  have h : (l::(xs++[r])).reverse.Nodup := (List.reverse_perm _).nodup_iff.2 simple
  simpa only [List.reverse_append,List.reverse_singleton,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] using h

theorem left_neighbours {p mid s : List V} {l r : V} (fan : (l::(mid++[r])).Nodup)
    (outer : (r::((s++p)++[l])).Nodup) (v : V) :
    contour (p++l::(mid++r::s)) l v ↔ v=mid.headD r ∨ v=(s++p).reverse.headD r := by
  rw [boundary_paths,from_start fan,from_end outer]

theorem right_neighbours {p mid s : List V} {l r : V} (fan : (l::(mid++[r])).Nodup)
    (outer : (r::((s++p)++[l])).Nodup) (v : V) :
    contour (p++l::(mid++r::s)) r v ↔ v=mid.reverse.headD l ∨ v=(s++p).headD l := by
  rw [boundary_paths,from_end fan,from_start outer]

theorem path_neighbours {l x r : V} {pre post : List V} (left : (l::(pre++[x])).Nodup)
    (right : (x::(post++[r])).Nodup) (v : V) :
    path l ((pre++x::post)++[r]) x v ↔ v=pre.reverse.headD l ∨ v=post.headD r := by
  simp only [List.append_assoc,List.cons_append]
  rw [cut_path l pre x,from_end left,from_start right]

theorem exposed_neighbours {l x r : V} {p pre post s : List V}
    (prefixSimple : (l::(pre++[x])).Nodup) (suffixSimple : (x::(post++[r])).Nodup)
    (outside : x∉r::((s++p)++[l])) (v : V) :
    contour (p++l::((pre++x::post)++r::s)) x v ↔ v=pre.reverse.headD l ∨ v=post.headD r := by
  rw [boundary_paths,path_neighbours prefixSimple suffixSimple]
  have no : ¬path r ((s++p)++[l]) x v := fun h => outside (endpoints h).1
  tauto

end MostLikelyDelaunay.GridDiskStars
