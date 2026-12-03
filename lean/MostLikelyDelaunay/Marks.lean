-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.BinaryOps
import MostLikelyDelaunay.MarkWindows
import MostLikelyDelaunay.DictTables

namespace MostLikelyDelaunay.Marks
open LayoutCode LayoutLists BinaryOps CellRealization

abbrev Zed := N × N
abbrev ZGrid := Zed × Zed
abbrev WindowWire := MarkWindows.Triple ZGrid
abbrev Tagged := ZGrid × (Dir × Shape)

def integer (z : Zed) : ℤ := (z.1.n:ℤ) - z.2.n
def point (p : ZGrid) : Grid := (integer p.1,integer p.2)
def window (w : WindowWire) : CycleRecords.Window := ((point w.1.1,point w.1.2),point w.2)
def interpret (t : ℚ) (r : Tagged) : Cell := ⟨point r.1,r.2.1,r.2.2,t⟩

def dirBits : Dir → Bool × Bool
  | .east => (false,false) | .north => (false,true)
  | .west => (true,false) | .south => (true,true)

def shapeBits : Shape → Bool × Bool
  | .cornerUp => (false,false) | .cornerDown => (false,true)
  | .straightUp => (true,false) | .straightDown => (true,true)

instance : Rep Dir := ⟨fun d=>enc (dirBits d)⟩
instance : Rep Shape := ⟨fun s=>enc (shapeBits s)⟩

theorem dir_injective : Function.Injective (@enc Dir _) := by
  rintro i j h
  cases i <;> cases j <;> first | rfl | exact (by decide : ¬ _ ) h | contradiction

def zle : Op (Zed × Zed) Bool :=
  let a := (fst.L.pair snd.R).comp plus
  let b := (snd.L.pair fst.R).comp plus
  (a.pair b).comp leOp

theorem zle_val (p q : Zed) : zle.val (p,q)=decide (integer p ≤ integer q) := by
  change decide (p.1.n+q.2.n ≤ q.1.n+p.2.n)=_
  unfold integer
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def direction : Op (ZGrid × ZGrid) Dir :=
  let leX := (fst.L.pair snd.L).comp zle
  let geX := (snd.L.pair fst.L).comp zle
  let leY := (fst.R.pair snd.R).comp zle
  choose leX (choose geX (choose leY (konst Dir.north) (konst Dir.south)) (konst Dir.east)) (konst Dir.west)

theorem direction_val (a b : ZGrid) : direction.val (a,b)=CycleRecords.direction (point a) (point b) := by
  change (if zle.val (a.1,b.1) then if zle.val (b.1,a.1) then
    (if zle.val (a.2,b.2) then Dir.north else Dir.south) else Dir.east else Dir.west)=_
  simp only [zle_val,decide_eq_true_eq,CycleRecords.direction,point]
  simp only [←not_le,ite_not]

private def dirMap (f : Dir → Dir) : Op Dir Dir :=
  Op.test dir_injective var (konst Dir.east) (konst (f .east))
    (Op.test dir_injective var (konst Dir.north) (konst (f .north))
      (Op.test dir_injective var (konst Dir.west) (konst (f .west)) (konst (f .south))))

private theorem dirMap_val (f : Dir → Dir) (d : Dir) : (dirMap f).val d=f d := by cases d <;> rfl

def shape : Op (Dir × Dir) Shape :=
  Op.test dir_injective snd (fst.comp (dirMap opposite)) (konst Shape.straightDown)
    (Op.test dir_injective snd (fst.comp (dirMap turn)) (konst Shape.cornerDown) (konst Shape.cornerUp))

def cycle : Op WindowWire Tagged :=
  let a := fst.R
  let out := (a.pair snd).comp direction
  let back := (a.pair fst.L).comp direction
  a.pair (out.pair ((out.pair back).comp shape))

theorem cycle_val (w : WindowWire) (t : ℚ) : interpret t (cycle.val w)=CycleRecords.cycleRecord t (window w) := by
  change Cell.mk _ (direction.val (w.1.2,w.2)) (if direction.val (w.1.2,w.1.1) =
    (dirMap opposite).val (direction.val (w.1.2,w.2)) then .straightDown else
    if direction.val (w.1.2,w.1.1) = (dirMap turn).val (direction.val (w.1.2,w.2)) then .cornerDown else .cornerUp) t=_
  simp only [direction_val,dirMap_val]
  rfl

def bridge : Op ZGrid Tagged := var.pair ((konst Dir.west).pair (konst Shape.cornerDown))

theorem bridge_val (z : ZGrid) (t : ℚ) : interpret t (bridge.val z)=bridgeCell (point z) t := rfl

def offset (a : ℕ) : Op Zed Zed := ((fst.pair (konst (N.mk a))).comp plus).pair snd

theorem offset_val (a : ℕ) (z : Zed) : integer ((offset a).val z)=integer z + a := by
  change ((↑(z.1.n+a):ℤ)-z.2.n)=(↑z.1.n-z.2.n)+a
  omega

def marked : Op ZGrid Tagged :=
  let centre := (fst.comp (offset 10)).pair (snd.comp (offset 20))
  centre.pair ((konst Dir.west).pair (konst Shape.straightDown))

theorem mark_val (z : ZGrid) (t : ℚ) :
    interpret t (marked.val z) = CycleRecords.cycleRecord t (DictTables.windowAtStart.val (point z)) := by
  change Cell.mk (integer ((offset 10).val z.1),integer ((offset 20).val z.2)) .west .straightDown t=_
  simp only [offset_val]
  let c : Grid := (integer z.1+10,integer z.2+20)
  have hw : DictTables.windowAtStart.val (point z)=
      ((CellRealization.next c .east,c),CellRealization.next c .west) := by
    change (((c.1+1,c.2),c),(c.1+(-1),c.2))=(((c.1+1,c.2),c),(c.1-1,c.2))
    simp only [sub_eq_add_neg]
  rw [hw]
  simp only [CycleRecords.cycleRecord,CycleRecords.direction_next]
  rfl

theorem mark_designated {n m} (D : OrthogonalVisibility.Bars n m) (v : Fin n) (z : ZGrid)
    (hz : point z=BarOutline.start (VisibilityOutline.outline D v)) (t : ℚ) :
    interpret t (marked.val z)=CycleRecords.cycleRecord t (Probability.designatedRow D v) := by
  rw [mark_val,hz,DictTables.designated_at]

end MostLikelyDelaunay.Marks
