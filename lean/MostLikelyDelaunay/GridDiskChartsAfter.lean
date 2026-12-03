-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskSurgery

namespace MostLikelyDelaunay.GridDiskStars.Cut

open GridDiskFan
variable {V : Type} [DecidableEq V] {c : Cut V} {T : Faces V} {rot : V → List V}

omit [DecidableEq V] in
theorem subpaths (l r x : V) (pre post : List V) (h : (l::((pre++x::post)++[r])).Nodup) :
    (l::(pre++[x])).Nodup ∧ (x::(post++[r])).Nodup := by
  have full : ((l::pre)++x::(post++[r])).Nodup := by simpa only [List.append_assoc,List.cons_append] using h
  obtain ⟨one,two,apart⟩ := List.nodup_append.mp full
  refine ⟨?_,two⟩
  change ((l::pre)++[x]).Nodup
  apply List.nodup_append.mpr
  refine ⟨one,by simp,?_⟩
  intro v hv w hw; rw [List.mem_singleton.mp hw]
  exact apart v hv x List.mem_cons_self

omit [DecidableEq V] in
private theorem not_ear (ok : Fan c T rot) : c.z∉c.new := by
  have separated := (List.nodup_append.mp ok.oldNodup).2.2
  have h := (List.nodup_cons.mp (List.nodup_append.mp ok.oldNodup).2.1).1
  obtain ⟨sh,no⟩ := old_short ok.oldNodup
  have nb : c.z∉c.before := fun he => separated _ he _ (by simp) rfl
  have nl : c.z≠c.l := fun e => h (e ▸ List.mem_cons_self)
  have nr : c.z≠c.r := fun e => no (e ▸ List.mem_cons_self)
  have ns : c.z∉c.after := fun he => no (.tail _ (List.mem_append_left _ he))
  have nmid : c.z∉c.mid := fun he => ok.newEntries _ he (by simp [old])
  simp [new,nb,nl,nr,ns,nmid]

omit [DecidableEq V] in
private theorem separated_from (ok : Fan c T rot) {v : V}
    (nl : v≠c.l) (nr : v≠c.r) (nm : v∉c.mid) : c.z∉rot v := by
  intro h
  have inside := (ok.forward v).1 (ok.symmetric _ _ h)
  simp [around,nl,nr,nm] at inside

omit [DecidableEq V] in
private theorem unordered_pair {a b x y : V} (ne : a≠b) (ha : a=x ∨ a=y) (hb : b=x ∨ b=y)
    {T : Faces V} {v} {ls : List V} (h : x≠y → Exterior T v ls x y) : Exterior T v ls a b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (ne rfl).elim
  · exact h ne
  · exact flip_chart (h ne.symm)
  · exact (ne rfl).elim

theorem all_boundary_charts (ok : Fan c T rot) (active : List V)
    (active_contains : ∀ x∈c.new,x∈active)
    (outer : BorderCharts T rot c.old) (inner : InnerCharts T rot active c.old) :
    BorderCharts (erase T c.z) (fun v => without c.z (rot v)) c.new := by
  intro v vw a b ab A B
  by_cases vl : v=c.l
  · subst v; exact left_chart ok outer ab A B
  by_cases vr : v=c.r
  · subst v; exact right_chart ok outer ab A B
  have vz : v≠c.z := fun eq => not_ear ok (eq ▸ vw)
  by_cases member : v∈c.mid
  · have fresh := ok.newEntries _ member
    obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp member
    have sp := ok.fanNodup
    change (c.l::(c.mid++[c.r])).Nodup at sp
    rw [split] at sp
    obtain ⟨prefixOk,suffixOk⟩ := subpaths _ _ _ _ _ sp
    have complementary : v∉c.r::((c.after++c.before)++[c.l]) := by
      intro e; apply fresh
      simp only [old,List.mem_append,List.mem_cons] at e ⊢; tauto
    have near (u) := exposed_neighbours prefixOk suffixOk complementary u
    change contour (c.before++c.l::(c.mid++c.r::c.after)) v a at A
    change contour (c.before++c.l::(c.mid++c.r::c.after)) v b at B
    rw [split] at A B
    apply unordered_pair ab ((near _).1 A) ((near _).1 B)
    intro separate
    have oldAtV := inner v (active_contains v vw) fresh
    have has : c.z∈rot v := ok.symmetric _ _ ((ok.forward _).2 (List.mem_cons_of_mem _ (List.mem_append_left _ member)))
    have triangles (w) (which : w=pre.reverse.headD c.l ∨ w=post.headD c.r) : T v c.z w := by
      apply ok.first; apply (ok.link _ _).2; rw [split]
      exact (path_neighbours prefixOk suffixOk _).2 which
    exact update_interior vz separate (ok.rotations v) has oldAtV (triangles _ (Or.inl rfl)) (triangles _ (Or.inr rfl))
  · have oldMem : v∈c.old := by
      simpa [old,new,vl,vr,vz,member] using vw
    have conn (u) := unchanged_boundary (p:=c.before) (s:=c.after) vl vr vz member u
    have prior := outer v oldMem a b ab ((conn _).1 A) ((conn _).1 B)
    exact unaffected_exterior vz (separated_from ok vl vr member) prior

theorem all_interior_charts (ok : Fan c T rot) (active : List V) (inner : InnerCharts T rot active c.old) :
    InnerCharts (erase T c.z) (fun v => without c.z (rot v)) (without c.z active) c.new := by
  intro v present outside
  obtain ⟨alive,neq⟩ := List.mem_filter.mp present
  have vz : v≠c.z := of_decide_eq_true neq
  have vl : v≠c.l := fun h => outside (by simp [new,h])
  have vr : v≠c.r := fun h => outside (by simp [new,h])
  have nm : v∉c.mid := fun h => outside (by simp [new,h])
  have vOld : v∉c.old := by
    simpa [old,new,vl,vr,vz,nm] using outside
  exact unaffected_interior vz (separated_from ok vl vr nm) (inner _ alive vOld)

end MostLikelyDelaunay.GridDiskStars.Cut
