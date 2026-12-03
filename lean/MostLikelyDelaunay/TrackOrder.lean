-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TrackArithmetic
import MostLikelyDelaunay.PlaneLayoutColumnCost
import MostLikelyDelaunay.PlaneLayoutGrid

namespace MostLikelyDelaunay.TrackOrder
open LayoutCode BinaryOps TrackArithmetic
open PlaneLayoutGrid PlaneLayoutDrawing PlaneLayoutSegments

set_option maxHeartbeats 1600000

abbrev Track := (N×N)×(N×N)
variable {α : Type} [Rep α]
def minN (a b : Op α N) := branch ((a.pair b).comp leOp) a b
def top : Op (Track×Track) Bool := (fst.R.L.pair snd.R.L).comp leOp

private def height (a : Op α Track) := sub (ofN a.R.L) (ofN a.L.L)
private def riseX (a : Op α Track) := sub (ofN a.R.R) (ofN a.L.R)
private def position (a : Op α Track) (y : Op α N) :=
  add (mul (ofN a.L.R) (height a)) (mul (sub (ofN y) (ofN a.L.L)) (riseX a))
private def tangent (a : Op α Track) (y : Op α N) :=
  Op.test injectN y a.R.L (neg (riseX a)) (riseX a)

def test : Op (Track×Track) Bool :=
  let a : Op (Track×Track) Track := fst
  let b : Op (Track×Track) Track := snd
  let y := minN a.R.L b.R.L
  let u := mul (position a y) (height b)
  let v := mul (position b y) (height a)
  let d := mul (tangent a y) (height b)
  let e := mul (tangent b y) (height a)
  branch ((a.L.L.pair y).comp leOp)
    (branch ((b.L.L.pair y).comp leOp)
      (branch (less u v) (konst true) (branch (equal u v) (less d e) (konst false))) (konst false)) (konst false)

def H (a : Track) : ℚ := (a.2.1.n:ℚ)-a.1.1.n
def X (a : Track) : ℚ := (a.2.2.n:ℚ)-a.1.2.n
def pos (a : Track) (y : ℕ) : ℚ := a.1.2.n*H a + ((y:ℚ)-a.1.1.n)*X a
def dir (a : Track) (y : ℕ) : ℚ := if y=a.2.1.n then -X a else X a

private theorem min_val (a b : Op α N) (z : α) :
    ((minN a b).val z).n=min (a.val z).n (b.val z).n := by
  by_cases h : (a.val z).n≤(b.val z).n
  · simp [minN,branch,Op.comp,Op.pair,leOp,h]
  · simp [minN,branch,Op.comp,Op.pair,leOp,h,min_eq_right (le_of_not_ge h)]
private theorem height_val (a : Op α Track) (z : α) : readS ((height a).val z)=H (a.val z) := by
  rw [height,sub_val,ofN_val,ofN_val];rfl
private theorem rise_val (a : Op α Track) (z : α) : readS ((riseX a).val z)=X (a.val z) := by
  rw [riseX,sub_val,ofN_val,ofN_val];rfl
private theorem position_val (a : Op α Track) (y : Op α N) (z : α) :
    readS ((position a y).val z)=pos (a.val z) (y.val z).n := by
  simp only [position,add_val,mul_val,sub_val,ofN_val,height_val,rise_val];rfl
private theorem tangent_val (a : Op α Track) (y : Op α N) (z : α) :
    readS ((tangent a y).val z)=dir (a.val z) (y.val z).n := by
  change readS (if y.val z=a.R.L.val z then (neg (riseX a)).val z else (riseX a).val z) = _
  unfold dir
  by_cases h : y.val z=a.R.L.val z
  · have hn : (y.val z).n = (a.val z).2.1.n := congrArg N.n h
    simp only [ite_eq_left_of_eq_true _ _ (eq_true h),neg_val,rise_val,ite_eq_left_of_eq_true _ _ (eq_true hn)]
  · have hn : (y.val z).n ≠ (a.val z).2.1.n := fun e=>h (congrArg N.mk e)
    simp only [ite_eq_right_of_eq_false _ _ (eq_false h),ite_eq_right_of_eq_false _ _ (eq_false hn),rise_val]

theorem test_value (a b : Track) :
    let y := min a.2.1.n b.2.1.n
    test.val (a,b) = decide (a.1.1.n≤y ∧ b.1.1.n≤y ∧
      (pos a y*H b<pos b y*H a ∨
       (pos a y*H b=pos b y*H a ∧ dir a y*H b<dir b y*H a))) := by
  intro y
  simp only [test,branch,less_val,equal_val,mul_val,position_val,tangent_val,height_val,
    konst, Op.comp, Op.pair, leOp, min_val, decide_eq_true_eq]
  change (if a.1.1.n≤y then (if b.1.1.n≤y then
    (if pos a y*H b<pos b y*H a then true else
      if pos a y*H b=pos b y*H a then decide (dir a y*H b<dir b y*H a) else false) else false) else false)=_
  grind

def gridTrack (P : GridInput n m) (e : Fin m) : Track :=
  ((⟨row P (lower P e)⟩,⟨P.x (lower P e)⟩),(⟨row P (upper P e)⟩,⟨P.x (upper P e)⟩))

private theorem height_pos (P : GridInput n m) (e : Fin m) : 0<H (gridTrack P e) := by
  apply sub_pos.mpr
  exact_mod_cast (drawing P).up e

private theorem grid_x (P : GridInput n m) (e : Fin m) (y : ℕ) :
    x (tracks (drawing P)) e y = pos (gridTrack P e) y / H (gridTrack P e) := by
  have hn := (height_pos P e).ne'
  unfold x tracks
  change ((gridTrack P e).1.2.n:ℚ) - (gridTrack P e).1.1.n * (X (gridTrack P e)/H (gridTrack P e)) + y * (X (gridTrack P e)/H (gridTrack P e))=_
  unfold pos
  field_simp [hn]
  ring

private theorem grid_side (P : GridInput n m) (e : Fin m) (y : ℕ) :
    side (tracks (drawing P)) e y = dir (gridTrack P e) y / H (gridTrack P e) := by
  let a := gridTrack P e
  change (if y=a.2.1.n then -(X a/H a) else X a/H a)=(if y=a.2.1.n then -X a else X a)/H a
  by_cases h:y=a.2.1.n
  · simp only [h,↓reduceIte,neg_div]
  · simp only [h,↓reduceIte]

theorem grid_before (P : GridInput n m) (a b : Fin m) :
    test.val (gridTrack P a,gridTrack P b)=PlaneLayoutSegments.before (tracks (drawing P)) a b := by
  let t := gridTrack P
  let y := min (t a).2.1.n (t b).2.1.n
  apply Bool.eq_iff_iff.mpr
  rw [test_value,decide_eq_true_eq,PlaneLayoutSegments.before_iff]
  change _ ↔ _ ∧ _ ∧ leftAt _ a b y
  unfold leftAt
  rw [grid_x P a y,grid_x P b y,grid_side P a y,grid_side P b y,
    div_lt_div_iff₀ (height_pos P a) (height_pos P b),
    div_eq_div_iff (height_pos P a).ne' (height_pos P b).ne',
    div_lt_div_iff₀ (height_pos P a) (height_pos P b)]
  rfl

end MostLikelyDelaunay.TrackOrder
