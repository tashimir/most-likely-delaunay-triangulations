-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LayoutBitBound

namespace MostLikelyDelaunay.GroupedContours

open BarOutline OutlineCost BitArithmeticWords OrthogonalVisibility VisibilityOutline

def grouped (w : ℕ) (bridges : List Grid) : List Bar → Meter (List (List Grid) × List Grid)
  | [] => ⟨([],bridges),4+bridges.length*(4*w+8)⟩
  | b::bs =>
    let s := runTrace w (start b) (corners b)
    let r := grouped w bridges bs
    ⟨(s.val::r.val.1,r.val.2),s.cost+r.cost+s.val.length*(4*w+8)+16⟩

theorem grouped_time (w : ℕ) (edges : List Grid) (bars : List Bar) :
    (grouped w edges bars).cost=(VisibilityWalkCost.enumerate w edges bars).cost := by
  induction bars with
  | nil => rfl
  | cons b bs ih => simp only [grouped,VisibilityWalkCost.enumerate,ih]

theorem grouped_value {B : ℕ} (edges : List Grid) (bars : List Bar)
    (valid : ∀ b∈bars, Bounded B b ∧ b.down.length+b.up.length≤3) :
    (grouped (word (B+20)) edges bars).val=(bars.map boundary,edges) := by
  induction bars with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨box,deg⟩ := valid b (by simp)
    simp only [grouped,(boundary_correct box deg).1,ih (fun x hx => valid x (.tail _ hx)),List.map_cons]

def run {n m : ℕ} (D : Bars n m) :=
  grouped (word (bound n m+20)) (LayoutBitBound.bridges D) (List.ofFn (outline D))

theorem exact_layout {n m : ℕ} (D : Bars n m) (cubic : DegreeThree D) :
    (run D).val=(LayoutBitBound.cycles D,LayoutBitBound.bridges D) ∧
    (run D).cost=(VisibilityWalkCost.run D).cost := by
  refine ⟨?_, grouped_time ..⟩
  rw [run,grouped_value]
  · simp [LayoutBitBound.cycles,List.map_ofFn,Function.comp_def]
  · intro b hb; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨outline_bounded D v,(VisibilityOutline.degree D cubic v).le⟩

end MostLikelyDelaunay.GroupedContours
