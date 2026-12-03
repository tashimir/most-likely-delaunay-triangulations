-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MarkCorners
import MostLikelyDelaunay.MarkCells

namespace MostLikelyDelaunay.MarkBoundary
open LayoutCode LayoutLists Marks MarkCorners MarkAxis

abbrev Leg := ℕ × ZGrid × ZGrid

def stroke : Op Leg (List ZGrid) :=
  let a := snd.L
  let b := snd.R
  let xSame := choose ((a.L.pair b.L).comp zle) ((b.L.pair a.L).comp zle) (konst false)
  let ys := (fst.pair (a.R.pair b.R)).comp axis
  let xs := (fst.pair (a.L.pair b.L)).comp axis
  choose xSame ((a.L.pair ys).comp (var (α:=ZGrid)).mapE)
    ((a.R.pair xs).comp (snd.pair fst).mapE)

theorem stroke_val (B : ℕ) (a b : ZGrid) (ha : BarOutline.InBox B (point a)) (hb : BarOutline.InBox B (point b)) :
    (stroke.val (2*B,a,b)).map point=BarOutline.stroke (point a) (point b) := by
  obtain ⟨a1,a2,a3,a4⟩:=ha
  obtain ⟨b1,b2,b3,b4⟩:=hb
  dsimp only [point] at a1 a2 a3 a4 b1 b2 b3 b4
  have hx : (integer b.1-integer a.1).natAbs ≤ 2*B := by omega
  have hy : (integer b.2-integer a.2).natAbs ≤ 2*B := by omega
  have chooseX : (if zle.val (a.1,b.1) then zle.val (b.1,a.1) else false) = decide (integer a.1=integer b.1) := by
    simp only [zle_val,decide_eq_true_eq]
    split <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  change ((if (if zle.val (a.1,b.1) then zle.val (b.1,a.1) else false) then
      (axis.val (2*B,a.2,b.2)).map (fun y=>(a.1,y)) else
      (axis.val (2*B,a.1,b.1)).map (fun x=>(x,a.2))).map point)=_
  have route : BarOutline.stroke (point a) (point b) =
      (if integer a.1=integer b.1 then (BarOutline.axis (integer a.2) (integer b.2)).map (fun y=>(integer a.1,y))
      else (BarOutline.axis (integer a.1) (integer b.1)).map (fun x=>(x,integer a.2))) := rfl
  rw [chooseX,route]
  simp only [decide_eq_true_eq]
  by_cases eq : integer a.1=integer b.1
  · rw [ite_eq_left eq,ite_eq_left eq,←axis_val _ _ _ hy,List.map_map,List.map_map]; rfl
  · rw [ite_eq_right eq,ite_eq_right eq,←axis_val _ _ _ hx,List.map_map,List.map_map]; rfl

private def surround : Op (ℕ × List ZGrid) (List ZGrid) :=
  let edges := snd.comp (MarkWindows.machine (default:ZGrid))
  (fst.pair edges).comp ((fst.pair (snd.L.R.pair snd.R)).comp stroke).flatE

private theorem aux_trace (first prev : ZGrid) (xs : List ZGrid) :
    (MarkWindows.aux first prev xs).flatMap (fun w=>BarOutline.stroke (point w.1.2) (point w.2))=
       BarOutline.trace (point first) (xs.map point) := by
  induction xs generalizing prev with
  | nil=>rfl
  | cons x xs ih=>
    simp only [MarkWindows.aux,List.flatMap_cons,BarOutline.trace,List.map_cons,ih]
    cases xs <;> rfl

private theorem aux_box {B : ℕ} {first prev : ZGrid} {xs : List ZGrid}
    (h : ∀ a∈xs, BarOutline.InBox B (point a)) (hf : BarOutline.InBox B (point first))
    {w : WindowWire} (mem : w∈MarkWindows.aux first prev xs) :
    BarOutline.InBox B (point w.1.2) ∧ BarOutline.InBox B (point w.2) := by
  induction xs generalizing prev with
  | nil=>cases mem
  | cons a xs ih=>
    rcases List.mem_cons.mp mem with rfl|more
    · refine ⟨h a (by simp),?_⟩
      cases xs with
      | nil=>exact hf
      | cons b bs=>exact h b (by simp)
    · exact ih (fun b m=>h b (.tail a m)) more

def boundary : Op (ℕ × BarWire) (List ZGrid) :=
  (fst.pair (snd.comp corners)).comp surround

theorem boundary_val (B : ℕ) (b : BarWire) (bound : BarOutline.Bounded B (bar b)) :
    (boundary.val (2*(B+20),b)).map point=BarOutline.boundary (bar b) := by
  let xs := corners.val b
  have box : ∀ p∈xs,BarOutline.InBox (B+20) (point p) := by
    intro p mem
    apply BarOutline.corners_box bound
    rw [←corners_val]
    exact List.mem_map_of_mem mem
  have fstEq : point (xs.headD default)=BarOutline.start (bar b) := by
    change point ((start.val b :: _).headD default)=_
    exact start_val b
  have firstBound : BarOutline.InBox (B+20) (point (xs.headD default)) := by
    rw [fstEq]
    apply BarOutline.corners_box bound
    simp [BarOutline.corners,BarOutline.start]
  change (((MarkWindows.machine default).val xs).flatMap (fun w=>stroke.val (2*(B+20),w.1.2,w.2))).map point=_
  rw [MarkWindows.computed,List.map_flatMap]
  have localEq : (MarkWindows.closed default xs).flatMap
      (fun w=>(stroke.val (2*(B+20),w.1.2,w.2)).map point)=
      (MarkWindows.closed default xs).flatMap (fun w=>BarOutline.stroke (point w.1.2) (point w.2)) := by
    apply List.flatMap_congr
    intro w mem
    obtain ⟨hw,hn⟩:=aux_box box firstBound mem
    exact stroke_val _ _ _ hw hn
  rw [localEq,MarkWindows.closed,aux_trace,fstEq]
  change BarOutline.trace _ ((corners.val b).map point)=_
  rw [corners_val]
  rfl

end MostLikelyDelaunay.MarkBoundary
