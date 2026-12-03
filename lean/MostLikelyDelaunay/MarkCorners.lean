-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MarkAxis

namespace MostLikelyDelaunay.MarkCorners
open LayoutCode LayoutLists Marks MarkAxis BinaryOps

abbrev BarWire := Zed × Zed × Zed × List ZGrid × List ZGrid
def bar (b : BarWire) : BarOutline.Bar :=
  ⟨integer b.1,integer b.2.1,integer b.2.2.1,b.2.2.2.1.map point,b.2.2.2.2.map point⟩

private def move [Rep α] (z : Op α Zed) (up : Bool) (k : ℕ) :=
  (z.pair (konst (N.mk k))).comp (shift up)

private def listOp [Rep α] [Rep β] : List (Op α β) → Op α (List β)
  | []=>konst []
  | x::xs=>(x.pair (listOp xs)).comp cons

def detour (up : Bool) : Op (Zed × ZGrid) (List ZGrid) :=
  let x := snd.L
  let y := snd.R
  let h := move fst up 10
  let x' := move x (!up) 20
  let cap := if up then y else move y true 2
  listOp [x.pair h,x.pair cap,x'.pair cap,x'.pair h]

theorem detour_val (up : Bool) (h : Zed) (p : ZGrid) :
    ((detour up).val (h,p)).map point=BarOutline.detour up (integer h) (point p) := by
  cases up <;> simp [detour,BarOutline.detour,listOp,Op.comp,Op.pair,fst,snd,cons,konst,move,point,shift_val]

def start : Op BarWire ZGrid := (move fst false 10).pair (move snd.R.L false 10)

def corners : Op BarWire (List ZGrid) :=
  let left := move (fst (α:=Zed)) false 10
  let right := move snd.L true 10
  let height := snd.R.L
  let bottom := move height false 10
  let top := move height true 10
  let lower := (height.pair snd.R.R.L).comp (detour false).flatE
  let upper := (height.pair snd.R.R.R).comp (detour true).flatE
  let rightSide := listOp [right.pair bottom,right.pair top]
  let last := listOp [left.pair top]
  (((((listOp [start]).pair lower).comp app).pair rightSide).comp app).pair ((upper.pair last).comp app) |>.comp app

theorem start_val (b : BarWire) : point (start.val b)=BarOutline.start (bar b) := by
  simp [point,start,bar,BarOutline.start,move,Op.pair,Op.comp,fst,snd,konst,shift_val]

theorem corners_val (b : BarWire) : (corners.val b).map point=BarOutline.corners (bar b) := by
  simp only [corners,Op.comp,Op.pair,fst,snd,listOp,cons,konst,app,Op.flatE,List.map_append,
    List.map_flatMap,List.map_cons,List.map_nil,detour_val,start_val,
    BarOutline.corners,BarOutline.start,bar,List.flatMap_map]
  simp [move,Op.comp,Op.pair,konst,point,shift_val,List.append_assoc]

end MostLikelyDelaunay.MarkCorners
