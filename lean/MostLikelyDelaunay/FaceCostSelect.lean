-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.FaceCostRational
import MostLikelyDelaunay.PlacementCostPolynomial
import MostLikelyDelaunay.PlacementCostBinary

namespace MostLikelyDelaunay.FaceCost

open GridCurves RationalClearanceBits

def diagonalP : PlacementCost.BoundExpr → P
  | .const c => .k c
  | .sites | .width => .var
  | .sum a b => .plus (diagonalP a) (diagonalP b)
  | .product a b => .times (diagonalP a) (diagonalP b)
  | .power a k => powP (diagonalP a) k

theorem diagonalP_at (p : PlacementCost.BoundExpr) (n : ℕ) :
    (diagonalP p).atN n = p.eval n n := by
  induction p <;> simp_all [diagonalP,P.atN,PlacementCost.BoundExpr.eval,powP_at]

theorem point_at_width (p : Point) : pointBound p (width p) := by
  constructor
  · exact (ratBound p.1).trans (Nat.pow_le_pow_right (by decide) (show width p.1 ≤ width p.1+width p.2+1 by omega))
  · exact (ratBound p.2).trans (Nat.pow_le_pow_right (by decide) (show width p.2 ≤ width p.1+width p.2+1 by omega))

theorem point_enlarge {p : Point} {b k : ℕ} (h : pointBound p b) (le : b≤k) : pointBound p k :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) le),h.2.trans (Nat.pow_le_pow_right (by decide) le)⟩

def selectWidth : P :=
  let k := P.plus (powP .var 3) (.k 2)
  let s := P.plus (.plus (.plus .var .var) (.times (.k 2) k)) (.k 1)
  .plus (.times (.k 2) (.plus s (.k 1))) (.k 1)

def selectC : Code (List Point × Point × ℚ) Point where
  val x := (PlacementCost.selectBinary x.1 x.2.1 x.2.2).1
  cost x := (PlacementCost.selectBinary x.1 x.2.1 x.2.2).2
  cap := .plus selectWidth (diagonalP PlacementCost.budgetFormula)
  valid x := by
    rcases x with ⟨ps,p,r⟩
    let N := width (ps,p,r)
    have hps : width ps ≤ N := by change _ ≤ width ps+(width p+width r+1)+1; omega
    have hp : width p ≤ N := by change _ ≤ width ps+(width p+width r+1)+1; omega
    have hr : width r ≤ N := by change _ ≤ width ps+(width p+width r+1)+1; omega
    have loc := point_enlarge (point_at_width p) hp
    have rad := (ratBound r).trans (Nat.pow_le_pow_right (by decide) hr)
    have len := (length_le_width ps).trans hps
    have selected := PlacementCost.selectBinary_spec ps p r N (fun a ha => point_enlarge (point_at_width _)
      ((width_le_of_mem ha).trans hps)) loc rad
    have charge := selected.2.trans (PlacementCost.budget_mono len (le_refl N))
    have indices : GenericPlacement.width ps.toFinset+1 ≤ 2^(N^3+2) := by
      have sites := Nat.pow_le_pow_left ((List.toFinset_card_le ps).trans len) 3
      have grow : N^3+2 ≤ 2^(N^3+2) := Nat.le_of_lt (Nat.lt_two_pow_self)
      unfold GenericPlacement.width; omega
    have out := RationalClearanceGridBits.selected_bound ps.toFinset loc rad indices
    change width (PlacementCost.selectBinary ps p r).1 + (PlacementCost.selectBinary ps p r).2 ≤
      selectWidth.atN N+(diagonalP PlacementCost.budgetFormula).atN N
    rw [selected.1,diagonalP_at]
    apply Nat.add_le_add _ charge
    change width (GenericPlacement.select ps.toFinset p r).1+width (GenericPlacement.select ps.toFinset p r).2+1 ≤ _
    have h1 := widthBound out.1; have h2 := widthBound out.2
    simp only [selectWidth,P.atN,powP_at]
    omega

theorem selectC_val (ps : List Point) (p : Point) (r : ℚ) :
    selectC.val (ps,p,r) = GenericPlacement.select ps.toFinset p r :=
  (PlacementCost.selectBinary_refines ps p r).1.trans (PlacementCost.selectList_value ..)

end MostLikelyDelaunay.FaceCost
