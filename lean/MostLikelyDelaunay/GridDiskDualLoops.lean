-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskDualFlanks

namespace MostLikelyDelaunay.GridDiskStars

open GridDiskFan GridDiskWalkColours
variable {V : Type} [DecidableEq V]

private theorem join_flanks {E F : Type} {sides : E → F × F} {x y z : F} {xs ys : List E}
    (one : Flanks sides x xs y) (two : Flanks sides y ys z) : Flanks sides x (xs++ys) z := by
  induction xs generalizing x with
  | nil => change x=y at one; subst x; exact two
  | cons e es ih => obtain ⟨a,h,p⟩ := one; exact ⟨a,h,ih p⟩

omit [DecidableEq V] in
private theorem cyclic_split (l r v w : V) (mid : List V) :
    ring l (mid++[r]) v w ↔ path l (mid++[r]) v w ∨ side r l v w := by
  rw [ring,List.append_assoc,List.singleton_append,cut_path l mid r [l]]
  simp [path]

theorem exterior_loop {F : Finset (Finset V)} {u l r : V} {ns : List V}
    (triple : ∀ f∈F,f.card=3) (noLoop : u∉ns) (simple : ns.Nodup)
    (chart : Exterior (triangles F) u ns l r) :
    ∃ order : List V,order.Perm ns ∧ Flanks (edgeSides F) none (order.map (fun x => {u,x})) none := by
  obtain ⟨mid,sc,start,finish,walk⟩ := chart_flanks triple noLoop simple chart
  have sp : (l::(mid++[r])).Nodup := sc.elim (fun h => sector_simple h simple)
    (fun h => sector_simple h (by simpa using simple))
  refine ⟨l::(mid++[r]),List.perm_ext_iff_of_nodup sp simple |>.2 ?_,?_⟩
  · intro x
    rcases sc with f|b
    · exact (sector_members f _).symm
    · simpa using (sector_members b x).symm
  · refine ⟨_,start,?_⟩
    rw [List.map_append]
    apply join_flanks walk
    exact ⟨none,finish.symm,rfl⟩

theorem interior_loop {F : Finset (Finset V)} {u : V} {ns : List V}
    (triple : ∀ f∈F,f.card=3) (noLoop : u∉ns) (simple : ns.Nodup)
    (degree : 3≤ns.length) (chart : Interior (triangles F) u ns) :
    ∃ face,Flanks (edgeSides F) face (ns.map (fun x => {u,x})) face := by
  obtain ⟨l,tail,rfl,cert⟩ := chart
  cases h : tail.reverse with
  | nil => have empty : tail=[] := by simpa using h
           simp [empty] at degree
  | cons r rev =>
    have tailEq : tail=rev.reverse++[r] := by simpa using congrArg List.reverse h
    rw [tailEq] at cert simple degree noLoop ⊢
    let mid := rev.reverse
    have loop (v) (hv : v∈l::(mid++[r])) : u≠v := fun eq => noLoop (eq ▸ hv)
    have notL := (List.nodup_cons.mp simple).1
    have notR : r∉mid := fun hr => (List.nodup_append.mp (List.nodup_cons.mp simple).2).2.2 _ hr _ List.mem_cons_self rfl
    have lr : l≠r := fun eq => notL (by simp [eq])
    have pos : mid≠[] := by intro hn; change rev.reverse=[] at hn; simp [hn] at degree
    have firstMember : mid.headD r∈mid := by cases hh : mid with
                                       | nil => exact (pos hh).elim
                                       | cons a rest => simp
    have lastMember : mid.reverse.headD l∈mid := by
      apply List.mem_reverse.mp
      cases hh : mid.reverse with
      | nil => exact (pos (by simpa using hh)).elim
      | cons a rest => simp
    have circular (v w) : triangles F u v w ↔ path l (mid++[r]) v w ∨ side r l v w :=
      (cert v w).trans (cyclic_split ..)
    have spoke := middle_flanks triple simple loop (fun x hx w => by
      have xl : x≠l := fun eq => notL (List.mem_append_left _ (eq ▸ hx))
      have xr : x≠r := fun eq => notR (eq ▸ hx)
      simp [circular x w,side,xl,xr,mid])
    have leftEdge := two_faces (loop l (by simp)) triple (loop r (by simp)).symm lr.symm
      (fun eq => notR (eq ▸ firstMember)) (fun w => by rw [circular,from_start simple]; simp [side,lr,or_comm,mid])
    have rightEdge := two_faces (loop r (by simp)) triple (loop l (by simp)).symm lr
      (fun eq => notL (List.mem_append_left _ (eq ▸ lastMember))) (fun w => by
        rw [circular,from_end simple]; simp [side,Ne.symm lr,or_comm,mid])
    refine ⟨some (triangleID u l r),_,leftEdge,?_⟩
    rw [List.map_append]
    apply join_flanks spoke
    refine ⟨_,?_,rfl⟩
    simpa only [triangleID_swap u r l,triangleID_swap u r (mid.reverse.headD l)] using Or.symm rightEdge

end MostLikelyDelaunay.GridDiskStars
