-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RationalOutput
import MostLikelyDelaunay.PlacementCostBinary

namespace MostLikelyDelaunay.RationalOutputBits
open GridCurves RationalClearanceBits PlacementCostExpr RationalOutput

private def sub (x y : ℚ) : Expr := .binary .minus (.atom x) (.atom y)
private def orientation (a b c : Point) : Expr := .binary .minus
  (.binary .times (sub b.1 a.1) (sub c.2 a.2))
  (.binary .times (sub b.2 a.2) (sub c.1 a.1))
private def squareNorm (a : Point) : Expr := .binary .plus
  (.binary .times (.atom a.1) (.atom a.1)) (.binary .times (.atom a.2) (.atom a.2))
private def part (a b c d : Point) : Expr := .binary .times (squareNorm a) (orientation b c d)
private def circle (a b c d : Point) : Expr := .binary .minus
  (.binary .plus (.binary .minus (part a b c d) (part b a c d)) (part c a b d)) (part d a b c)

def orientMeter (a b c : Point) := binaryEval (orientation a b c)
def circleMeter (a b c d : Point) := binaryEval (circle a b c d)
def costCap (B : ℕ) := 95*tick (95*(B+1)+1)

private theorem orient_leaves {a b c : Point} {B : ℕ}
    (ha : pointBound a B) (hb : pointBound b B) (hc : pointBound c B) :
    boundedLeaves B (orientation a b c) :=
  ⟨⟨⟨hb.1,ha.1⟩,⟨hc.2,ha.2⟩⟩,⟨⟨hb.2,ha.2⟩,⟨hc.1,ha.1⟩⟩⟩

private theorem part_leaves {a b c d : Point} {B : ℕ}
    (ha : pointBound a B) (hb : pointBound b B) (hc : pointBound c B) (hd : pointBound d B) :
    boundedLeaves B (part a b c d) :=
  ⟨⟨⟨ha.1,ha.1⟩,⟨ha.2,ha.2⟩⟩,orient_leaves hb hc hd⟩

theorem orient_cost {a b c : Point} {B : ℕ} (ha : pointBound a B) (hb : pointBound b B)
    (hc : pointBound c B) :
    (orientMeter a b c).val = GridCurves.orient a b c ∧ (orientMeter a b c).cost≤costCap B := by
  obtain ⟨v,w⟩:=binaryEval_spec (orientation a b c)
  refine ⟨v, (w.trans (safe _ (orient_leaves ha hb hc)).2).trans ?_⟩
  change 15*tick (15*(B+1)+1)≤95*tick (95*(B+1)+1)
  exact Nat.mul_le_mul (by decide) (tick_mono (by omega))

theorem circle_cost {a b c d : Point} {B : ℕ} (ha : pointBound a B) (hb : pointBound b B)
    (hc : pointBound c B) (hd : pointBound d B) :
    (circleMeter a b c d).val=GridCurves.incircle a b c d ∧ (circleMeter a b c d).cost≤costCap B := by
  have leaves : boundedLeaves B (circle a b c d) :=
    ⟨⟨⟨part_leaves ha hb hc hd,part_leaves hb ha hc hd⟩,part_leaves hc ha hb hd⟩,
      part_leaves hd ha hb hc⟩
  obtain ⟨v,w⟩:=binaryEval_spec (circle a b c d)
  refine ⟨v.trans ?_,w.trans (safe _ leaves).2⟩
  simp only [val,circle,part,squareNorm,orientation,sub,Op.value,GridCurves.incircle,
    GridCurves.orient,GridCurves.normSq,pow_two]

theorem signature_table_cost {n B : ℕ} (p : Fin n→Point) (width : ∀ i,pointBound (p i) B) :
    (∑ u : Triple n,(orientMeter (p u.1) (p u.2.1) (p u.2.2)).cost) +
    (∑ u : Four n,(circleMeter (p u.1) (p u.2.1) (p u.2.2.1) (p u.2.2.2)).cost)
      ≤ (n^3+n^4)*costCap B := by
  have a := Finset.sum_le_sum (s:=(Finset.univ : Finset (Triple n)))
    (g:=fun _=>costCap B) fun u _=> (orient_cost (width u.1) (width u.2.1) (width u.2.2)).2
  have b := Finset.sum_le_sum (s:=(Finset.univ : Finset (Four n)))
    (g:=fun _=>costCap B) fun u _=> (circle_cost (width u.1) (width u.2.1) (width u.2.2.1) (width u.2.2.2)).2
  have h:=Nat.add_le_add a b
  simpa only [Finset.sum_const,nsmul_eq_mul,(scan_sizes n).1,(scan_sizes n).2.1, Nat.cast_id, add_mul] using h

end MostLikelyDelaunay.RationalOutputBits
