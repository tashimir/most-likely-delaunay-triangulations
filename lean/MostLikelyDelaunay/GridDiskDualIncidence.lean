-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskChartsAfter

namespace MostLikelyDelaunay.GridDiskStars

open GridDiskFan
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem opposite_internal {l r v : V} {pre post : List V} (simple : (l::((pre++v::post)++[r])).Nodup) :
    let a := pre.reverse.headD l
    let b := post.headD r
    a≠b ∧ ∀ w,path l ((pre++v::post)++[r]) v w ↔ w=a ∨ w=b := by
  dsimp
  obtain ⟨left,right⟩ := Cut.subpaths _ _ _ _ _ simple
  have all : ((l::pre)++v::(post++[r])).Nodup := by simpa only [List.append_assoc,List.cons_append] using simple
  have apart := (List.nodup_append.mp all).2.2
  refine ⟨apart _ (by simpa using Cut.head_in pre.reverse l) _ (List.mem_cons_of_mem _ ?_),path_neighbours left right⟩
  have h := Cut.head_in post r
  rcases List.mem_cons.mp h with e|p
  · exact List.mem_append_right _ (List.mem_singleton.mpr e)
  · exact List.mem_append_left _ p

omit [DecidableEq V] in
theorem circular_opposites {T : Faces V} {u v : V} {ns : List V}
    (chart : Interior T u ns) (sp : ns.Nodup) (deg : 3≤ns.length) (inRot : v∈ns) :
    ∃ a b, a≠b ∧ ∀ w, T u v w ↔ w=a ∨ w=b := by
  obtain ⟨prior,after,eq⟩ := List.mem_iff_append.mp inRot
  obtain ⟨x,xs,hx,word⟩ := chart
  have atV : Link T u (ring v (after++prior)) := by
    cases prior with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show x::xs=v::after from hx.symm.trans eq)
      simpa using word
    | cons p ps =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show x::xs=p::(ps++v::after) from hx.symm.trans eq)
      exact fun a b => (word a b).trans (rotate_ring _ _ _ _ _ _)
  have rigid : (v::(after++prior)).Nodup :=
    List.perm_append_comm.nodup_iff.1 (eq ▸ sp : (prior++v::after).Nodup)
  have long : 2≤(after++prior).length := by simp [eq] at deg; simp; omega
  cases h : after++prior with
  | nil => simp [h] at long
  | cons l rest =>
    cases hr : rest.reverse with
    | nil => have empty : rest=[] := by simpa using hr
             simp [h,empty] at long
    | cons r rs =>
      have mid : rest=rs.reverse++[r] := by simpa using congrArg List.reverse hr
      have cut : after++prior=l::(rs.reverse++[r]) := h.trans (congrArg _ mid)
      rw [cut] at rigid atV
      have dg := List.nodup_cons.mp rigid
      have sep : l≠r := fun e => (List.nodup_cons.mp dg.2).1 (by simp [e])
      refine ⟨l,r,sep,fun w => (atV _ _).trans ⟨end_neighbour dg.1,?_⟩⟩
      intro either
      rcases either with lcase|rcase
      · rw [lcase]; exact Or.inl (Or.inl ⟨rfl,rfl⟩)
      · rw [rcase]; apply Or.inr
        change path l ((rs.reverse++[r])++[v]) v r
        rw [List.append_assoc,List.singleton_append,cut_path l rs.reverse r [v]]
        exact Or.inr (Or.inl (Or.inr ⟨rfl,rfl⟩))

variable [Fintype V]

theorem count_exterior {T : Faces V} {u v l r : V} {ns : List V} (chart : Exterior T u ns l r)
    (sp : ns.Nodup) (member : v∈ns) :
    (opposite T u v).card=if v=l ∨ v=r then 1 else 2 := by
  classical
  obtain ⟨mid,ordering,h⟩ := chart
  have inPath : v∈l::(mid++[r]) := ordering.elim
    (fun f => (sector_members f v).1 member) (fun b => (sector_members b v).1 (List.mem_reverse.mpr member))
  have nodup := ordering.elim (fun f => sector_simple f sp) (fun b => sector_simple b (by simpa using sp))
  by_cases vl : v=l
  · subst v
    have eq : opposite T u l={mid.headD r} := by
      ext w; simpa only [opposite,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using (h l w).trans (from_start nodup w)
    simp [eq]
  by_cases vr : v=r
  · subst v
    have eq : opposite T u r={mid.reverse.headD l} := by
      ext w; simpa only [opposite,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using (h r w).trans (from_end nodup w)
    simp [eq]
  have inside : v∈mid := by simpa [vl,vr] using inPath
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp inside
  obtain ⟨separate,op⟩ := opposite_internal nodup
  have eq : opposite T u v={a.reverse.headD l,b.headD r} := by
    ext w; simpa only [opposite,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using (h v w).trans (op w)
  rw [eq,Finset.card_pair separate]; simp [vl,vr]

theorem count_interior {T : Faces V} {u v : V} {ns : List V} (chart : Interior T u ns)
    (sp : ns.Nodup) (deg : 3≤ns.length) (inRot : v∈ns) : (opposite T u v).card=2 := by
  classical
  obtain ⟨a,b,ab,h⟩ := circular_opposites chart sp deg inRot
  have eq : opposite T u v={a,b} := by
    ext w; simpa only [opposite,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using h w
  simp [eq,ab]

end MostLikelyDelaunay.GridDiskStars
