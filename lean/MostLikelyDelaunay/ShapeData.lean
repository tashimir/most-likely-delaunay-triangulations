-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ShapePrefix
import MostLikelyDelaunay.DictPrimitives

namespace MostLikelyDelaunay.ShapeData
open BarOutline FaceCost BitArithmeticWords OrthogonalVisibility VisibilityOutline GridSparseLabelBits
open GridSparseLabels GridSparseTableBits ShapePrefix DictPrimitives
open scoped DictPrimitives

abbrev Named := ℕ × Grid × List Grid
abbrev Shape := List Named × List Grid
abbrev Grouped := List ℕ × List Grid × (List (List Grid) × List Grid)

def pack : Code Grouped Shape :=
  let v := Code.fstC (α:=List ℕ) (β:=List Grid × (List (List Grid) × List Grid))
  let p := Code.sndC (α:=List ℕ) (β:=List Grid × (List (List Grid) × List Grid))
  Code.pair (Code.compose zipC (Code.pair v (Code.compose zipC (Code.pair (Code.left p) (Code.left (Code.right p)))))) (Code.right (Code.right p))

def starts (D : Bars n m) := List.ofFn (fun v=>start (outline D v))
def grouped (ds : List ℕ) (D : Bars n m) : Grouped :=
  (ds,starts D,(LayoutBitBound.cycles D,LayoutBitBound.bridges D))

def target (raw : List GridEdgeListProducer.Arc) (D : Bars (names raw).length m) : Shape :=
  (List.ofFn (fun v=>((names raw).get v,start (outline D v),Probability.walk D v)),LayoutBitBound.bridges D)

theorem pack_exact (raw : List GridEdgeListProducer.Arc) (D : Bars (names raw).length m) :
    pack.val (grouped (names raw) D)=target raw D := by
  change ((names raw).zip ((starts D).zip (LayoutBitBound.cycles D)),_)=_
  rw [starts,LayoutBitBound.cycles,zip_fn]
  conv_lhs => lhs; arg 1; rw [←List.ofFn_get (names raw)]
  rw [zip_fn];rfl

private theorem names_width (l : List ℕ) : width l=volume l+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => change a.bits.length+1+width l=a.bits.length+1+volume l+1;omega

def sourceP : P :=
  let n:=P.times (.k 2) .var
  let box:=P.plus (.times (.k 3000) (powP (.plus n (.k 1)) 2)) (.k 20)
  let point:=P.plus (.times (.k 2) (.plus box (.k 2))) (.k 1)
  let startsP:=P.plus (.times n (.plus point (.k 1))) (.k 1)
  .plus (.plus (.plus .var (.k 1)) startsP)
    (.plus (.comp LayoutBitBound.dataP (.plus n (.k 2))) (.k 2))

theorem grouped_width (raw : List GridEdgeListProducer.Arc) (D : Bars (names raw).length m)
    (deg : DegreeThree D) : width (grouped (names raw) D)≤sourceP.atN (inputBits raw) := by
  let I:=inputBits raw
  let N:=2*I
  let B:=3000*(N+1)^2+20
  have n : (names raw).length≤N := (GridSparsePipeline.input_fits raw).2.1
  have box : OrthogonalVisibility.bound (names raw).length m+20≤B :=
    Nat.add_le_add_right ((quadratic_grid (edge_count D deg)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right n 1) 2))) _
  have head : ∀ v, width (start (outline D v))≤2*(B+2)+1 := by
    intro v
    have mem : start (outline D v)∈corners (outline D v) := by simp [start,corners]
    have h:=LayoutBitBound.point_width (corners_box (outline_bounded D v) mem)
    omega
  have a:=listWidth_bound (starts D) (2*(B+2)+1) (fun x hx=>by
    obtain ⟨v,rfl⟩:=List.mem_ofFn.mp hx
    exact head v)
  rw [show (starts D).length=(names raw).length from List.length_ofFn] at a
  have a' := a.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ n) 1)
  have b:=LayoutBitBound.data_bound D deg 0 0
  have w0 : width (0:ℚ)=1 := by decide
  change width (LayoutBitBound.cycles D,LayoutBitBound.bridges D)+(width (0:ℚ)+width (0:ℚ)+1)+1≤_ at b
  rw [w0] at b
  have bn:=LayoutBitBound.dataP.monotone (show (names raw).length+1+1≤N+2 by omega)
  have nm:width (names raw)≤I+1 := (names_width _).le.trans (Nat.add_le_add_right (names_volume raw) _)
  change width (names raw)+(width (starts D)+width (LayoutBitBound.cycles D,LayoutBitBound.bridges D)+1)+1≤_
  simp only [sourceP,P.atN,powP_at]
  change _≤I+1+(N*(2*(B+2)+1+1)+1)+(LayoutBitBound.dataP.atN (N+2)+2)
  omega

end MostLikelyDelaunay.ShapeData
