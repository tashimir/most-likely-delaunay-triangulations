-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.LatticeNormalize
import MostLikelyDelaunay.ArmSort
import MostLikelyDelaunay.VisibilityOutline
import MostLikelyDelaunay.MarkCorners

namespace MostLikelyDelaunay.ChartArms
open LayoutCode LayoutLists LayoutFrameTools LatticeNormalize MarkCorners
open Marks BinaryOps

abbrev IndexPair := ℕ×ℕ
abbrev Record := IndexPair × IndexPair
def natZ : Op ℕ Zed := MarkAxis.binary.pair (konst (N.mk 0))
def natGrid : Op IndexPair ZGrid := (fst.comp natZ).pair (snd.comp natZ)
theorem natZ_val (n : ℕ) : integer (natZ.val n)=(n:ℤ) := by change (n:ℤ)-0=n;ring
theorem natGrid_val (p : IndexPair) : point (natGrid.val p)=((p.1:ℤ),(p.2:ℤ)) := by
  exact congrArg₂ Prod.mk (natZ_val _) (natZ_val _)

private def kTimes [Rep α] (k : ℕ) (a : Op α ℕ) := ((konst k).pair a).comp mulU
private def get [Rep α] [Rep β] (xs : Op α (List β)) (i : Op α ℕ) (d : β) :=
  (i.pair xs).comp (nthD d)

def edgeRow : Op (Chart×ℕ) Record :=
  let i : Op (Chart×ℕ) ℕ := snd
  let c : Op (Chart×ℕ) Chart := fst
  let ends := get c.R.R i (0,0)
  let low := get c.L.R ends.L 0
  let high := get c.L.R ends.R 0
  ends.pair ((kTimes 100 (get c.R.L i 0)).pair (kTimes 50 (low.add high)))

def edges : Op Chart (List Record) :=
  (var.pair ((snd.R.comp length).comp range)).comp edgeRow.mapE

def inc (up : Bool) : Op (ℕ×Record) (List IndexPair) :=
  Op.test injectNat fst (if up then snd.L.L else snd.L.R)
    ((snd.R.pair (konst [])).comp cons) (konst [])

def order (up : Bool) : Op (IndexPair×IndexPair) Bool :=
  if up then (snd.L.pair fst.L).comp le else (fst.L.pair snd.L).comp le

def arms (up : Bool) : Op (ℕ×List Record) (List ZGrid) :=
  ((inc up).flatE.comp (CellSort.sort (order up))).comp (OpMap natGrid)

abbrev Tables := Chart × List Record
def barAt : Op (Tables×ℕ) BarWire :=
  let i : Op (Tables×ℕ) ℕ := snd
  let c : Op (Tables×ℕ) Chart := fst.L
  let limb := i.pair fst.R
  let scale := fun (xs : Op (Tables×ℕ) (List ℕ)) => (kTimes 100 (get xs i 0)).comp natZ
  (scale c.L.L.L).pair ((scale c.L.L.R).pair ((scale c.L.R).pair
    ((limb.comp (arms false)).pair (limb.comp (arms true)))))

def bridges : Op (List Record) (List ZGrid) :=
  OpMap ((snd.L.pair (snd.R.add (konst 1))).comp natGrid)

def build : Op Chart (List BarWire×List ZGrid) :=
  let data:=var.pair edges
  let vs:=(fst.R.comp length).comp range
  ((data.pair vs).comp barAt.mapE).pair (edges.comp bridges)

def row (D : OrthogonalVisibility.Bars n m) (e : Fin m) : Record :=
  let l := OrthogonalVisibility.ybase D (D.level (D.low e))+(D.low e).val
  let h := OrthogonalVisibility.ybase D (D.level (D.high e))+(D.high e).val
  (((D.low e).val,(D.high e).val),OrthogonalVisibility.column D e,50*(l+h))

private theorem nth_val [Rep α] (f : Fin n→α) (i : Fin n) (d : α) : (nthD d).val (i.val,List.ofFn f)=f i := by
  change ((List.ofFn f).drop i.val).headD d=f i
  simp [List.headD_eq_head?_getD,List.head?_drop]

theorem edge_at (D : OrthogonalVisibility.Bars n m) (e : Fin m) : edgeRow.val (spec D,e.val)=row D e := by
  let ends := fun j : Fin m=>((D.low j).val,(D.high j).val)
  let lev := fun v : Fin n=>OrthogonalVisibility.ybase D (D.level v)+v.val
  let col := fun j : Fin m=>OrthogonalVisibility.xbase D (D.column j)+j.val+1
  change ((nthD (0,0)).val (e.val,List.ofFn ends),
    100*(nthD 0).val (e.val,List.ofFn col),50*((nthD 0).val (((nthD (0,0)).val (e.val,List.ofFn ends)).1,List.ofFn lev)+
    (nthD 0).val (((nthD (0,0)).val (e.val,List.ofFn ends)).2,List.ofFn lev)))=_
  rw [nth_val ends e,nth_val col e,nth_val lev (D.low e),nth_val lev (D.high e)];rfl

private theorem map_range (f : ℕ→α) (g : Fin n→α) (h : ∀ i : Fin n,f i.val=g i) :
    (List.range n).map f=List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simpa only [List.getElem_map,List.getElem_range,List.getElem_ofFn] using h ⟨i,by simpa using hi⟩

theorem edge_table (D : OrthogonalVisibility.Bars n m) : edges.val (spec D)=List.ofFn (row D) := by
  change (List.range (List.ofFn (fun e:Fin m=>((D.low e).val,(D.high e).val))).length).map _=_
  rw [List.length_ofFn]
  exact map_range _ _ (edge_at D)

theorem midpoint (D : OrthogonalVisibility.Bars n m) (e : Fin m) :
    (((row D e).2.1:ℤ),((row D e).2.2:ℤ))=VisibilityOutline.armOf D e := by
  apply Prod.ext
  · rfl
  · unfold row VisibilityOutline.armOf OrthogonalVisibility.corridor RouteGeometry.mid OrthogonalVisibility.level
    dsimp only
    push_cast
    omega

private abbrev Endpoint (D : OrthogonalVisibility.Bars n m) (up : Bool) : Fin m→Fin n :=
  if up then D.low else D.high
private def cmp (up : Bool) (a b : BarOutline.Arm) := if up then decide (b.1≤a.1) else decide (a.1≤b.1)

private theorem selected (D : OrthogonalVisibility.Bars n m) (v : Fin n) (up : Bool)
    (xs : List (Fin m)) :
    (xs.map (row D)).flatMap (fun p=>(inc up).val (v.val,p))
      = (xs.filter (fun e=>decide (Endpoint D up e=v))).map (fun e=>(row D e).2) := by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    simp only [List.map_cons,List.flatMap_cons,ih]
    by_cases h: Endpoint D up e=v
    · have k:v.val=(Endpoint D up e).val:=congrArg Fin.val h.symm
      cases up <;> simp_all [inc,row,Endpoint,Op.test,fst,snd,Op.L,Op.R,Op.comp,Op.pair,cons,konst]
    · have k:v.val≠(Endpoint D up e).val:=fun eq=>h (Fin.ext eq.symm)
      cases up <;> simp_all [inc,row,Endpoint,Op.test,fst,snd,Op.L,Op.R,Op.comp,Op.pair,cons,konst]

private def liftArm (p : IndexPair) : BarOutline.Arm := (p.1,p.2)
theorem arm_table (D : OrthogonalVisibility.Bars n m) (v : Fin n) (up : Bool) :
    ((arms up).val (v.val,List.ofFn (row D))).map point =
      (((VisibilityOutline.ends (Endpoint D up) v).map (VisibilityOutline.armOf D)).mergeSort (cmp up)) := by
  let xs := VisibilityOutline.ends (Endpoint D up) v
  let f := fun e:Fin m=>(row D e).2
  change ((PlaneLayoutOrder.columns (fun a b=>(order up).val (a,b)) _).map natGrid.val).map point=_
  rw [List.map_map]
  have lift : point ∘ natGrid.val=liftArm := funext natGrid_val
  rw [lift,List.ofFn_eq_map]
  dsimp only [Op.flatE]
  rw [selected]
  change (PlaneLayoutOrder.columns _ (xs.map f)).map liftArm=_
  have test (a b:IndexPair) : (order up).val (a,b)=cmp up (liftArm a) (liftArm b) := by
    cases up <;> simp [order,cmp,liftArm,Op.comp,Op.pair,Op.L,fst,snd,le]
  rw [← PlaneLayoutColumnCost.map_columns liftArm _ (cmp up) (fun a b=>(test a b).symm)]
  have values : (xs.map f).map liftArm=xs.map (VisibilityOutline.armOf D) := by
    rw [List.map_map]; exact List.map_congr_left (fun e _=>midpoint D e)
  rw [values]
  apply ArmSort.agrees
  · intro a b c;cases up <;> simp [cmp] <;> omega
  · intro a b;cases up <;> simp [cmp] <;> omega

private theorem bridge_at (D : OrthogonalVisibility.Bars n m) (e : Fin m) :
    point (natGrid.val ((row D e).2.1,(row D e).2.2+1))=RouteGeometry.bridge (OrthogonalVisibility.corridor D e) := by
  have eq := congrArg Prod.snd (midpoint D e)
  rw [natGrid_val]; apply Prod.ext
  · rfl
  · change (((row D e).2.2+1:ℕ):ℤ)=RouteGeometry.mid (OrthogonalVisibility.corridor D e)+1
    push_cast;exact congrArg (·+1) eq

private theorem bar_at (D : OrthogonalVisibility.Bars n m) (v : Fin n) :
    bar (barAt.val ((spec D,List.ofFn (row D)),v.val))=VisibilityOutline.outline D v := by
  let L := fun v:Fin n=>OrthogonalVisibility.xbase D (D.left v)
  let R := fun v:Fin n=>OrthogonalVisibility.xbase D (D.right v)+m+1
  let Y := fun v:Fin n=>OrthogonalVisibility.ybase D (D.level v)+v.val
  change BarOutline.Bar.mk (integer (natZ.val (100*(nthD 0).val (v.val,List.ofFn L))))
    (integer (natZ.val (100*(nthD 0).val (v.val,List.ofFn R))))
    (integer (natZ.val (100*(nthD 0).val (v.val,List.ofFn Y))))
    (((arms false).val (v.val,List.ofFn (row D))).map point)
    (((arms true).val (v.val,List.ofFn (row D))).map point)=_
  rw [natZ_val,natZ_val,natZ_val,nth_val L v,nth_val R v,nth_val Y v,arm_table,arm_table]
  rfl

theorem outlines (D : OrthogonalVisibility.Bars n m) :
    (build.val (spec D)).1.map bar=List.ofFn (VisibilityOutline.outline D) ∧
    (build.val (spec D)).2.map point=List.ofFn (fun e=>RouteGeometry.bridge (OrthogonalVisibility.corridor D e)) := by
  constructor
  · change ((List.range (spec D).1.2.length).map (fun i=>barAt.val ((spec D,edges.val (spec D)),i))).map bar=_
    rw [List.map_map,edge_table,show (spec D).1.2.length=n from List.length_ofFn]
    exact map_range _ _ (bar_at D)
  · change ((edges.val (spec D)).map (fun p=>natGrid.val (p.2.1,p.2.2+1))).map point=_
    rw [edge_table,List.map_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext (bridge_at D))

end MostLikelyDelaunay.ChartArms
