-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CellRealizationWindows
import MostLikelyDelaunay.CellRealizationOriented

namespace MostLikelyDelaunay.CellRealization

open CycleRecords OrthogonalVisibility RouteGeometry
open BarOutline (boundary)
open VisibilityOutline (outline)

def records {n m} (D : Bars n m) (t t' : ℚ) :=
  cells (List.ofFn fun v => boundary (outline D v)) (List.ofFn fun e => bridge (corridor D e)) t t'

private theorem member {n m} {D : Bars n m} {t t' : ℚ} {c : Cell} :
    c∈records D t t' ↔ (∃ i, ∃ w∈windows (boundary (outline D i)), cycleRecord t w=c) ∨
      ∃ e, bridgeCell (bridge (corridor D e)) t'=c := by
  simp only [records,cells,List.mem_append,List.mem_flatMap,List.mem_ofFn,List.mem_map]
  constructor
  · rintro (⟨_,⟨i,rfl⟩,w,hit,eq⟩|⟨_,⟨e,rfl⟩,eq⟩)
    · exact .inl ⟨i,w,hit,eq⟩
    · exact .inr ⟨e,eq⟩
  · rintro (⟨i,w,hit,eq⟩|⟨e,eq⟩)
    · exact .inl ⟨_,⟨i,rfl⟩,w,hit,eq⟩
    · exact .inr ⟨_,⟨e,rfl⟩,eq⟩

private theorem central {xs : List Grid} {w : Window} (h : w∈windows xs) : w.1.2∈xs := by
  rw [←middle xs]; exact List.mem_map.mpr ⟨w,h,rfl⟩

private theorem same_cycle {n m} {D : Bars n m} (ok : Clear D) {i j : Fin n} {p q : Grid}
    (hi : p∈boundary (outline D i)) (hj : q∈boundary (outline D j)) (h : close p q) : i=j := by
  by_contra ne
  exact vertex_separation (chart D ok) (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    (fun eq => ne (layout_levels D eq)) (OrthogonalSolid.boundary_solid D ok i hi)
    (OrthogonalSolid.boundary_solid D ok j hj) h

private theorem bridge_off {n m} {D : Bars n m} (ok : Clear D) {i : Fin n} {w : Window}
    (hw : w∈windows (boundary (outline D i))) (e : Fin m) : w.1.2≠bridge (corridor D e) := by
  intro eq
  exact bridge_off_solid (chart D ok) (List.mem_ofFn.mpr ⟨e,rfl⟩) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    (eq ▸ OrthogonalSolid.boundary_solid D ok i (central hw))

private theorem enough {n m} (D : Bars n m) (ok : Clear D) (i : Fin n) :
    3≤(boundary (outline D i)).length := by
  obtain ⟨a,b,h⟩ := OrthogonalOrder.designated_turn D ok i
  rw [h]; simp only [List.length_append,List.length_cons]; omega

private def tipWindow (e : Corridor) : Side → Window
  | .lower => (((e.x,mid e-1),tip e .lower),(e.x-1,mid e))
  | .upper => (((e.x,mid e+3),tip e .upper),(e.x+1,mid e+2))

private theorem at_tip {n m} (D : Bars n m) (ok : Clear D) (e : Fin m) (s : Side) :
    tipWindow (corridor D e) s ∈ windows (boundary (outline D (OrthogonalOrder.atVertex D e s))) := by
  have h := OrthogonalOrder.bridge_turn D ok e s
  cases s <;> exact interior_window h

private theorem tip_middle (e : Corridor) (s : Side) : (tipWindow e s).1.2=tip e s := by cases s <;> rfl

private theorem tip_port (e : Corridor) (s : Side) (t : ℚ) (d : Dir) (h : bridge e=next (tip e s) d) :
    d∈ports (cycleRecord t (tipWindow e s)) := by
  cases s <;> cases d <;>
    simp_all [cycleRecord,cycleCell,direction,ports,entry,side,facing,tipWindow,tip,bridge,next,opposite,turn,Prod.ext_iff]

theorem canonical_routed {n m} (D : Bars n m) (ok : Clear D) (t t' : ℚ) : Routed (records D t t') := by
  constructor
  · intro c hc q hq eq
    rcases member.mp hc with ⟨i,w,hw,rfl⟩|⟨e,rfl⟩ <;> rcases member.mp hq with ⟨j,u,hu,rfl⟩|⟨f,rfl⟩
    · change w.1.2=u.1.2 at eq
      have same := same_cycle ok (central hw) (central hu) (eq ▸ close_refl _)
      subst j
      exact congrArg (cycleRecord t) (window_unique (RouteRanked.nodup D ok i) hw hu eq)
    · exact False.elim (bridge_off ok hw f eq)
    · exact False.elim (bridge_off ok hu e eq.symm)
    · exact congrArg (fun p => bridgeCell p t') eq
  · intro c hc q hq d hit
    rcases member.mp hc with ⟨i,w,hw,rfl⟩|⟨e,rfl⟩ <;> rcases member.mp hq with ⟨j,u,hu,rfl⟩|⟨f,rfl⟩
    · change u.1.2=next w.1.2 d at hit
      have adj : adjacent w.1.2 u.1.2 := by rw [hit]; exact next_adjacent _ _
      have same := same_cycle ok (central hw) (central hu) (adjacent_close adj)
      subst j
      obtain ⟨diff,within⟩ := window_directions (OutlineValidity.actual_sides D ok i) (RouteRanked.even D i)
        (enough D ok i) hw
      rw [cycleRecord,cycle_ports _ _ _ _ diff]
      rcases within d (by rw [←hit]; exact central hu) with eq|eq <;> simp [eq]
    · change bridge (corridor D f)=next w.1.2 d at hit
      have adj : adjacent (bridge (corridor D f)) w.1.2 := by rw [hit]; exact reverse_adjacent (next_adjacent _ _)
      obtain ⟨s,_,eq⟩ := (bridge_neighbours (chart D ok) (List.mem_ofFn.mpr ⟨f,rfl⟩)
        (List.mem_ofFn.mpr ⟨i,rfl⟩)).mp ⟨OrthogonalSolid.boundary_solid D ok i (central hw),adj⟩
      have special := at_tip D ok f s
      have same_pos := eq.trans (tip_middle _ _).symm
      have same := same_cycle ok (central hw) (central special) (same_pos ▸ close_refl _)
      have hmem : tipWindow (corridor D f) s∈windows (boundary (outline D i)) := same ▸ special
      rw [window_unique (RouteRanked.nodup D ok i) hw hmem same_pos]
      exact tip_port _ s t d (by rwa [←eq])
    · change u.1.2=next (bridge (corridor D e)) d at hit
      have hu' := OrthogonalSolid.boundary_solid D ok j (central hu)
      have adj : adjacent (bridge (corridor D e)) u.1.2 := by rw [hit]; exact next_adjacent _ _
      obtain ⟨s,_,eq⟩ := (bridge_neighbours (chart D ok) (List.mem_ofFn.mpr ⟨e,rfl⟩)
        (List.mem_ofFn.mpr ⟨j,rfl⟩)).mp ⟨hu',adj⟩
      have dir := hit.symm.trans eq
      rw [bridge_ports]
      cases s <;> cases d <;> simp_all [next,bridge,tip,Prod.ext_iff]
    · change bridge (corridor D f)=next (bridge (corridor D e)) d at hit
      have near : close (bridge (corridor D e)) (bridge (corridor D f)) := by
        rw [hit]; exact adjacent_close (next_adjacent _ _)
      by_cases same : corridor D e=corridor D f
      · rw [same] at hit
        have bad := next_adjacent (bridge (corridor D f)) d
        rw [←hit] at bad
        simp [adjacent] at bad
      · exact False.elim (bridges_apart (chart D ok) (List.mem_ofFn.mpr ⟨e,rfl⟩) (List.mem_ofFn.mpr ⟨f,rfl⟩) same near)

theorem canonical_parameters {n m} (D : Bars n m) {t t' : ℚ} (h : 0<t ∧ t<1/4) (h' : 0<t' ∧ t'<1/4) :
    Parameters (records D t t') := by
  intro c hc
  rcases member.mp hc with ⟨_,_,_,rfl⟩|⟨_,rfl⟩
  · exact h
  · exact h'

theorem canonical_completion {n m} (D : Bars n m) (ok : Clear D) {t t' : ℚ}
    (ht : 0<t ∧ t<1/4) (ht' : 0<t' ∧ t'<1/4) :
    CompletionTheorem.Specification (allSites (records D t t')) (centres (records D t t')) := by
  obtain ⟨_,_,done⟩ := complete_from_cells
  exact (done _ (canonical_routed D ok t t') (canonical_parameters D ht ht')).1

theorem canonical_bridge {n m} (D : Bars n m) (ok : Clear D) (i : Fin m) (t t' : ℚ) :
    let e := corridor D i
    let lo := cycleCell (tip e .lower) .west .south t
    let hi := cycleCell (tip e .upper) .east .north t
    let x := bridgeCell (bridge e) t'
    lo∈records D t t' ∧ hi∈records D t t' ∧ x∈records D t t' ∧
    ports lo=[.west,.south,.north] ∧ ports hi=[.east,.north,.south] ∧ ports x=[.west,.south,.north] ∧
    shift (centre lo.pos) (unit .north)=shift (centre x.pos) (unit .south) ∧
    shift (centre hi.pos) (unit .south)=shift (centre x.pos) (unit .north) := by
  intro e lo hi x
  refine ⟨member.mpr (Or.inl ⟨_,_,at_tip D ok i .lower,?_⟩),
    member.mpr (Or.inl ⟨_,_,at_tip D ok i .upper,?_⟩),member.mpr (Or.inr ⟨i,rfl⟩),rfl,rfl,rfl,?_,?_⟩
  · simp [lo,e,cycleRecord,direction,tipWindow,tip]
  · simp [hi,e,cycleRecord,direction,tipWindow,tip]
  · change shift (centre (tip e .lower)) (unit .north)=shift (centre (bridge e)) (unit .south)
    simp [shift,centre,tip,bridge,unit]; ring
  · change shift (centre (tip e .upper)) (unit .south)=shift (centre (bridge e)) (unit .north)
    simp [shift,centre,tip,bridge,unit]; ring

theorem canonical_designated {n m} (D : Bars n m) (ok : Clear D) (i : Fin n) (t t' : ℚ) :
    let b := outline D i
    let z : Grid := (b.left,b.level+10)
    cycleCell z .west .east t∈records D t t' ∧ ports (cycleCell z .west .east t)=[.west,.east,.north] ∧
    ∀ e : Fin m, ¬adjacent (bridge (corridor D e)) z := by
  intro b z
  let w : Window := ((next z .east,z),next z .west)
  have hit : w∈windows (boundary b) := interior_window (OrthogonalOrder.designated_turn D ok i)
  refine ⟨member.mpr (Or.inl ⟨i,w,hit,?_⟩),rfl,?_⟩
  · simp only [w,cycleRecord,direction_next]
  · intro e adj
    have off := (OrthogonalSolid.designated_strip D ok i 0 (by decide)).2 e
    apply off
    change close (bridge (corridor D e)) (b.left+0,b.level+10)
    rw [add_zero]
    exact adjacent_close adj

end MostLikelyDelaunay.CellRealization
