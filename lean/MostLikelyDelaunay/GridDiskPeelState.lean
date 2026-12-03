-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskChartsAfter
import MostLikelyDelaunay.GridDiskBase
import MostLikelyDelaunay.GridDiskResidualMesh
import MostLikelyDelaunay.GridDiskChoice
import MostLikelyDelaunay.GridDiskFanOrder

namespace MostLikelyDelaunay.GridDiskPeel
open GridContourPeeling GridDiskFan GridDiskStars BitGridInputBoundary
variable {V : Type} [DecidableEq V]

def filtered (R : V → List V) (active : List V) (v : V) :=
  if v∈active then (R v).filter (fun w => decide (w∈active)) else []

structure Disk (a b : V) (R : V → List V) (active outer : List V) (M : Mesh V) : Prop where
  poles : a≠b
  boundary : ∃ mid,outer=a::(mid++[b])
  labels : active.Nodup
  vertices : ∀ v,v∈active ↔ v∈M.vertices
  contourSimple : outer.Nodup
  included : ∀ v∈outer,v∈active
  contourEdges : ∀ u v,contour outer u v → graph M.edges u v
  stars : ∀ v,(filtered R active v).Nodup
  edges : ∀ u v,v∈filtered R active u ↔ graph M.edges u v
  border : BorderCharts (triangles M.faces) (filtered R active) outer
  inner : InnerCharts (triangles M.faces) (filtered R active) active outer
  innerDegree : ∀ v∈active, v∉outer → 3≤(filtered R active v).length
  terminal : outer=[a,b] → ∀ w∈active,w=a ∨ w=b

theorem symmetry (M : Mesh V) (x y : V) : graph M.edges x y → graph M.edges y x := by
  simpa only [graph,Finset.pair_comm y x] using (id : graph M.edges x y → graph M.edges x y)

theorem no_loop (M : Mesh V) (x : V) : ¬graph M.edges x x := by
  intro h; have := M.edgeSize _ h; simp at this

theorem frame_chart {active outer : List V} {R : V → List V} {M : Mesh V} {a b : V}
    (D : Disk a b R active outer M) (s : Frame V) (form : s.outline=outer) :
    Exterior (triangles M.faces) s.centre (filtered R active s.centre) s.left s.right := by
  have h := D.contourSimple
  rw [←form] at h
  have short : ([s.left,s.centre,s.right]++s.after).Nodup := by
    have whole : (s.before++([s.left,s.centre,s.right]++s.after)).Nodup := by simpa [Frame.outline] using h
    exact (List.nodup_append.mp whole).2.1
  have lr : s.left≠s.right := fun e => (List.nodup_cons.mp short).1 (by simp [e])
  apply D.border s.centre (by rw [←form]; simp [Frame.outline]) _ _ lr
  · rw [←form]; simp only [Frame.outline,List.append_assoc,List.singleton_append]; change contour (s.before++s.left::([s.centre]++s.right::s.after)) s.centre s.left
    apply (boundary_paths ..).2
    exact .inl (.inl (.inr ⟨rfl,rfl⟩))
  · rw [←form]; simp only [Frame.outline,List.append_assoc,List.singleton_append]; change contour (s.before++s.left::([s.centre]++s.right::s.after)) s.centre s.right
    apply (boundary_paths ..).2
    exact .inl (.inr (.inl (.inl ⟨rfl,rfl⟩)))

private theorem found_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (w : xs.findSome? f=some b) : ∃ x∈xs,f x=some b := by
  induction xs with
  | nil => simp at w
  | cons x xs ih =>
    cases e : f x with
    | some y => simp [e] at w; exact ⟨x,by simp,by rw [e,w]⟩
    | none => obtain ⟨y,hy,good⟩ := ih (by simpa [e] using w); exact ⟨y,.tail _ hy,good⟩

theorem scan_selected {rot : V → List V} {outer : List V} {s : Frame V} {mid : List V}
    (result : scan rot outer=some (s,mid)) :
    s∈framesFrom [] outer ∧ candidate s (rot s.centre)=some mid := by
  obtain ⟨x,hx,yes⟩ := found_mem result
  cases cand : candidate x (rot x.centre) with
  | none => simp [cand] at yes
  | some y => simp [cand] at yes; obtain ⟨rfl,rfl⟩ := yes; exact ⟨hx,cand⟩

private theorem valid_candidate {s : Frame V} {ns mid : List V} (yes : candidate s ns=some mid) :
    (∀ w∈mid, w∉s.outline) ∧ (∀ w∈ns, w∈s.left::(mid++[s.right])) := by
  unfold candidate at yes
  obtain ⟨order,_,h⟩ := found_mem yes
  cases eq : middle s.left s.right order with
  | none => simp [eq] at h
  | some items =>
    rw [eq] at h
    dsimp only [Bind.bind,Option.bind] at h
    split at h
    next ok => cases Option.some.inj h; exact ⟨ok.2.2.2.1,ok.2.2.2.2⟩
    next => contradiction

def cut (s : Frame V) (mid : List V) : Cut V := ⟨s.before,s.left,s.centre,s.right,s.after,mid⟩

omit [DecidableEq V] in
theorem before_eq (s : Frame V) (mid : List V) : (cut s mid).old=s.outline := by
  simp [cut,Cut.old,Frame.outline]

theorem selected_fan {active outer : List V} {R : V → List V} {M : Mesh V} {a b : V}
    (D : Disk a b R active outer M) {s : Frame V} {mid : List V} (form : s.outline=outer)
    (yes : candidate s (filtered R active s.centre)=some mid) :
    (cut s mid).Fan (triangles M.faces) (filtered R active) := by
  obtain ⟨clean,covers⟩ := valid_candidate yes
  obtain ⟨xs,sector,link⟩ := frame_chart D s form
  have mem (v) : v∈filtered R active s.centre ↔ v∈s.left::(xs++[s.right]) := by
    rcases sector with f|b
    · exact sector_members f v
    · simpa using sector_members b v
  have sp : (s.left::(xs++[s.right])).Nodup := sector.elim (fun h => sector_simple h (D.stars _))
    (fun h => sector_simple h (by simpa using D.stars s.centre))
  have good (w) (h : w∈xs) : w∉s.outline := by
    have inRot := (mem w).2 (by simp [h])
    have ans := covers w inRot
    have wl : w≠s.left := fun eq => (List.nodup_cons.mp sp).1 (by simp [←eq,h])
    have wr : w≠s.right := fun eq => (List.nodup_append.mp (List.nodup_cons.mp sp).2).2.2 _ h _ List.mem_cons_self eq
    exact clean _ (by simpa [wl,wr] using ans)
  have same := candidate_in_order (D.stars _) good sector
  have eq := Option.some.inj (yes.symm.trans same)
  subst xs
  refine ⟨(before_eq s mid ▸ form ▸ D.contourSimple),sp,?_,mem,link,D.stars,?_,?_⟩
  · intro w hw; rw [before_eq]; exact clean w hw
  · exact fun x y h => (D.edges _ _).2 (symmetry M _ _ ((D.edges _ _).1 h))
  · intro x y z h; simpa only [triangles,Finset.insert_comm x y] using h

end MostLikelyDelaunay.GridDiskPeel
