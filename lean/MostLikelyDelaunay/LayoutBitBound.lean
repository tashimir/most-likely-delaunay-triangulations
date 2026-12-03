-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CycleRecordCost
import MostLikelyDelaunay.VisibilityWalkCost
import MostLikelyDelaunay.RoutingInput

namespace MostLikelyDelaunay.LayoutBitBound

open FaceCost OrthogonalVisibility VisibilityOutline BarOutline CycleRecordCost CellRealizationCost

def cycles {n m : ℕ} (D : Bars n m) := List.ofFn fun v => boundary (outline D v)
def bridges {n m : ℕ} (D : Bars n m) := List.ofFn fun e => RouteGeometry.bridge (corridor D e)
def data {n m : ℕ} (D : Bars n m) (t t' : ℚ) : Input := ((cycles D,bridges D),(t,t'))

theorem coord_width {B : ℕ} {z : ℤ} (hz : InRange B z) : width z≤B+2 := by
  have a : z.natAbs≤B := by obtain ⟨_,_⟩ := hz; omega
  change (RationalClearance.height (z:ℚ)).log2+1≤_
  have h : RationalClearance.height (z:ℚ) ≤ B+1 := by
    simp only [RationalClearance.height,Rat.num_intCast,Rat.den_intCast,max_le_iff]; omega
  have := Nat.log2_le_self (RationalClearance.height (z:ℚ)); omega

theorem point_width {B : ℕ} {p : Grid} (hp : InBox B p) : width p≤2*(B+2)+1 := by
  obtain ⟨a,b,c,d⟩ := hp
  have hx := coord_width ⟨a,b⟩; have hy := coord_width ⟨c,d⟩
  change width p.1+width p.2+1≤_; omega

def boxP : P := .plus (.times (.k 3000) (.times (.plus .var (.k 1)) (.plus .var (.k 1)))) (.k 20)
def pointP : P := .plus (.times (.k 2) (.plus boxP (.k 2))) (.k 1)
def contourP : P := .plus (.times (.times (.k 32) boxP) (.plus pointP (.k 1))) (.k 1)
def cyclesP : P := .plus (.times .var (.plus contourP (.k 1))) (.k 1)
def bridgesP : P := .plus (.times (.times (.k 3) .var) (.plus pointP (.k 1))) (.k 1)
def dataP : P := .plus (.plus (.plus cyclesP bridgesP) (.k 1)) (.plus .var (.k 2))

theorem data_bound {n m : ℕ} (D : Bars n m) (cubic : DegreeThree D) (t t' : ℚ) :
    width (data D t t') ≤ dataP.atN (n+width t+width t') := by
  let N := n+width t+width t'
  have nn : n≤N := by dsimp [N]; omega
  have hm := edge_count D cubic
  have rr : bound n m+20≤boxP.atN N := by
    have h := quadratic_grid hm
    have h' := Nat.mul_le_mul_left 3000 (Nat.pow_le_pow_left (Nat.add_le_add_right nn 1) 2)
    change bound n m+20≤3000*((N+1)*(N+1))+20
    rw [←pow_two]; omega
  have widthOf {p : Grid} (hp : InBox (bound n m+20) p) : width p≤pointP.atN N := by
    have h := point_width hp
    change _ ≤ 2*(boxP.atN N+2)+1; omega
  have each (v : Fin n) : width (boundary (outline D v))≤contourP.atN N := by
    obtain ⟨sz,mem⟩ := boundary_bounds (outline_bounded D v) (VisibilityOutline.degree D cubic v).le
    have h := listWidth_bound _ _ (fun p hp => widthOf (mem p hp))
    have len : (boundary (outline D v)).length≤32*boxP.atN N := sz.trans (Nat.mul_le_mul_left _ rr)
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
  have wc : width (cycles D)≤cyclesP.atN N := by
    have h := listWidth_bound (cycles D) (contourP.atN N) (by
      intro ys hy; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hy; exact each v)
    rw [show (cycles D).length=n by simp [cycles]] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ nn) 1)
  have wb : width (bridges D)≤bridgesP.atN N := by
    have h := listWidth_bound (bridges D) (pointP.atN N) (by
      intro p hp; obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨a,b,c,d⟩ := arm_bounded D e
      unfold armOf at a b c d
      apply widthOf
      unfold InBox RouteGeometry.bridge
      dsimp only [corridor,Prod.fst,Prod.snd] at *; push_cast; omega)
    rw [show (bridges D).length=m by simp [bridges]] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hm.trans (Nat.mul_le_mul_left 3 nn))) 1)
  change width (cycles D)+width (bridges D)+1+(width t+width t'+1)+1 ≤
    cyclesP.atN N+bridgesP.atN N+1+(N+2)
  dsimp [N] at *; omega

theorem qbits_width (q : ℚ) : CompletionBudget.qbits q ≤ 4*width q+3 := by
  have hn : q.num.natAbs.log2 ≤ (RationalClearance.height q).log2 :=
    by simp only [Nat.log2_eq_log_two]; exact Nat.log_monotone (le_max_left ..)
  have hd : q.den.log2 ≤ (RationalClearance.height q).log2 :=
    by simp only [Nat.log2_eq_log_two]; exact Nat.log_monotone (le_max_right ..)
  change _ ≤ 4*((RationalClearance.height q).log2+1)+3
  unfold CompletionBudget.qbits; omega

theorem tape_width (cs : List CellRealization.Cell) : tapeLength cs≤8*width cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have h₁ := qbits_width (c.pos.1:ℚ); have h₂ := qbits_width (c.pos.2:ℚ); have ht := qbits_width c.t
    change 5+_+_+_+tapeLength cs≤8*(width (c.pos.1:ℚ)+width (c.pos.2:ℚ)+width c.t+7+1+width cs)
    omega

end MostLikelyDelaunay.LayoutBitBound
