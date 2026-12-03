-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskPeelState

namespace MostLikelyDelaunay.GridDiskPeel
open GridContourPeeling GridDiskFan GridDiskStars BitGridInputBoundary
variable {V : Type} [DecidableEq V]

def Noncrossing (a b : V) (R : V→List V) : Prop :=
  ∀ {active outer : List V} {M : Mesh V}, Disk a b R active outer M →
    ∀ {B : ℕ} (vs : Fin (B+1) → V), List.ofFn vs=outer → 2≤B →
      NoCross vs (fun x y => y∈filtered R active x)

theorem frame_present_active {active outer : List V} {M : Mesh V} {R : V→List V} {a b : V}
    (D : Disk a b R active outer M) {s : Frame V} (mem : s∈framesFrom [] outer) :
    s.centre∈active := by
  have form : s.outline=outer := by simpa using frames_sound [] outer mem
  apply D.included; rw [←form]; simp [Frame.outline]

theorem scan_total {active outer : List V} {M : Mesh V} {R : V→List V} {a b : V}
    (D : Disk a b R active outer M) (nc : Noncrossing a b R) (nonterm : outer≠[a,b]) :
    ∃ s mid,scan (filtered R active) outer=some (s,mid) := by
  obtain ⟨mid,form⟩ := D.boundary
  cases mid with
  | nil => exact (nonterm (by simpa using form)).elim
  | cons w ws =>
    have len : outer.length=ws.length+2+1 := by simp [form]
    let vs (i : Fin (ws.length+2+1)) := outer[i.val]'(by rw [len]; exact i.isLt)
    have eq : List.ofFn vs=outer := by
      apply List.ext_getElem
      · simp [len]
      · intro i h1 h2; simp only [List.getElem_ofFn,vs]
    obtain ⟨⟨s,ns⟩,chosen⟩ := choose_on_disk vs (filtered R active) (by omega)
      (fun u v h => (D.edges ..).2 (symmetry M _ _ ((D.edges ..).1 h)))
      (fun v h => no_loop M v ((D.edges ..).1 h)) D.stars (nc D vs eq (by omega)) (by
        rw [eq]; intro s hm
        have form : s.outline=outer := by simpa using frames_sound [] outer hm
        obtain ⟨xs,order,_⟩ := frame_chart D s form
        exact order.imp sector_corner sector_corner)
    exact ⟨s,ns,eq ▸ chosen⟩

private theorem find_agree {α β : Type} (f g : α→Option β) (xs : List α)
    (eq : ∀ x∈xs,f x=g x) : xs.findSome? f=xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons,eq x List.mem_cons_self,ih (fun x h => eq x (.tail _ h))]

theorem scan_ungated {active outer : List V} {M : Mesh V} {R : V→List V} {a b : V}
    (D : Disk a b R active outer M) :
    scan (fun v => (R v).filter (fun w => decide (w∈active))) outer=scan (filtered R active) outer := by
  apply find_agree
  intro s hs; simp [filtered,frame_present_active D hs]

end MostLikelyDelaunay.GridDiskPeel
