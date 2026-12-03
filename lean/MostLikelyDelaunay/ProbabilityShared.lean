-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityOrder

namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CycleRecords CellRealization RouteGeometry GeometryLabels

theorem ports_diff (D : Bars n m) (H : GridCellContactModel.Contacts D) (q : Id D v) :
    direction (window D q).1.2 (window D q).2 ≠ direction (window D q).1.2 (window D q).1.1 := by
  have mem := (rows D v).get_mem q
  have h := window_adjacent mem
  have len : (walk D v).length=(rows D v).length := by simpa [rows] using (congrArg List.length (middle (walk D v))).symm
  have width : 3≤(walk D v).length := len ▸ row_count D H v
  have ne := (window_values (H.simpleCycles v) width mem).2.2
  intro eq
  exact ne ((next_direction h.1).symm.trans ((congrArg (next _) eq.symm).trans (next_direction h.2)))

theorem port_a (p : Grid) (a b : Dir) (t : ℚ) :
    site (cycleCell p a b t) 0 = shift (centre p) (unit a) := by cases a <;> rfl

theorem port_b (p : Grid) (a b : Dir) (t : ℚ) (ne : a≠b) :
    site (cycleCell p a b t) 1 = shift (centre p) (unit b) := by
  cases a <;> cases b <;> first | rfl | exact (ne rfl).elim

theorem meet_next (p : Grid) (d : Dir) :
    shift (centre p) (unit d) = shift (centre (next p d)) (unit (opposite d)) := by
  cases d <;> apply Prod.ext <;> simp [shift,centre,unit,next,opposite,turn] <;> ring

theorem reversed {p q : Grid} (adj : adjacent p q) : direction q p=opposite (direction p q) := by
  have h := (next_direction adj).symm
  generalize dEq : direction p q=d at h ⊢
  rw [h]
  have back : next (next p d) (opposite d)=p := by cases d <;> simp [next,opposite,turn]
  conv_lhs => arg 2; rw [←back]
  exact direction_next ..

theorem cycle_shared (D : Bars n m) (H : GridCellContactModel.Contacts D) (t : ℚ) (q : Id D v) :
    site (cycleRecord t (window D (pred q))) 0=site (cycleRecord t (window D q)) 1 := by
  have pp:=predecessor_windows D q
  have h : adjacent (window D q).1.2 (window D q).1.1 := (window_adjacent ((rows D v).get_mem q)).1
  change site (cycleCell _ _ _ t) 0=site (cycleCell _ _ _ t) 1
  rw [port_a,port_b _ _ _ _ (ports_diff D H q),pp.1,pp.2,reversed h]
  exact (by simpa only [next_direction h] using (meet_next (window D q).1.2 (direction (window D q).1.2 (window D q).1.1)).symm)

theorem bridge_shared (D : Bars n m) (H : GridCellContactModel.Contacts D) (t u : ℚ) (e : Fin m) (s : Side) :
    site (cycleRecord t (window D (onEdge D H e s).2)) 2 =
    site (bridgeCell (bridge (corridor D e)) u) (match s with | .lower => 1 | .upper => 2) := by
  unfold onEdge; rw [recover]
  cases s <;> apply Prod.ext <;>
    simp [site,tipRow,cycleRecord,cycleCell,direction,tip,bridge,bridgeCell,vertices,localSites,
      side,entry,place,rotate,unit,centre,shift,opposite,turn] <;> ring

end MostLikelyDelaunay.Probability
