-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.BoxNumbers
import MostLikelyDelaunay.PlacedCells
import MostLikelyDelaunay.ExtractTypes

namespace MostLikelyDelaunay.DictPoint
open LayoutCode LayoutLists BinaryOps SiteFractions Marks
open ExtractTypes (Q qval)
open GridCurves BoxNumbers
set_option maxRecDepth 4096

private theorem prodInj [Rep α] [Rep β] (a : Function.Injective (@enc α _))
    (b : Function.Injective (@enc β _)) : Function.Injective (@enc (α×β) _) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have s:=SiteLookup.split h
  exact Prod.ext (a s.1) (b s.2)

theorem ratInj : Function.Injective (@enc ℚ _) := by
  intro a b h
  have f : SiteRead.fraction a=SiteRead.fraction b :=
    (prodInj (prodInj injectN injectN) injectN) h
  exact (SiteRead.reads a).2.symm.trans ((congrArg val f).trans (SiteRead.reads b).2)

def index : Op (Point×List Point) N := (LayoutIndex.idx (prodInj ratInj ratInj)).comp MarkAxis.binary

private theorem index_val (x : Point) (xs : List Point) : (index.val (x,xs)).n=xs.idxOf x := by
  simp only [index,Op.comp,LayoutIndex.idx,MarkAxis.binary]
  induction xs with
  | nil=>rfl
  | cons a l ih=>
    by_cases h:a=x
    · subst a; simp
    · simp [h,ih]
private def nth (j : ℕ) : Op (List Point) Point := ((konst j).pair var).comp (CellRows.get (0,0))
private theorem nth_val (j : ℕ) (ps : List Point) : (nth j).val ps=ps[j]?.getD (0,0) := by
  change (ps.drop j).headD _=_
  simp [List.headD_eq_head?_getD,List.head?_drop]

def four : Op (List Point × List Point) Q :=
  let label (j : ℕ) := ((snd.comp (nth j)).pair fst).comp index
  ((label 0).pair (label 1)).pair ((label 2).pair (label 3))

theorem labels (xs vs : List Point) (i : Fin 4) :
    qval (four.val (xs,vs)) i=xs.idxOf (vs[i.val]?.getD (0,0)) := by
  have aux (k : ℕ) : xs.idxOf ((nth k).val vs)=xs.idxOf (vs[k]?.getD (0,0)) :=
    congrArg xs.idxOf (nth_val k vs)
  let label (k : ℕ) := (index.val ((nth k).val vs,xs)).n
  change ![label 0,label 1,label 2,label 3] i=_
  have h (k : ℕ) : label k=xs.idxOf (vs[k]?.getD (0,0)) := (index_val _ _).trans (aux k)
  rcases i with ⟨i,hi⟩
  interval_cases i <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3

abbrev Context := List Point × (N × SiteLocal.Ratio)

def cellQ : Op (Context × Tagged) Q :=
  let geo := (fst.R.L.pair (fst.R.R.pair snd)).comp PlacedCells.cellSites
  (fst.L.pair (geo.comp (OpMap pointOut))).comp four

def step (r : N) (i : ℕ) := N.mk ((r.n+r.n+4)*i)
def stepOp : Op (N×ℕ) N := mnum native (anum (anum fst fst) (konst (N.mk 4))) (snd.comp MarkAxis.binary)

theorem computed (xs : List Point) (r : ℕ) (i : Fin n) (z : Tagged) (j : ℕ) :
    qval (cellQ.val ((xs,step ⟨r⟩ i.val,SitePowers.dyadic.val j),z))=
      fun k=>xs.idxOf (GeometryLabels.site (GeometryAssembly.moveCell r i (interpret (Enumerated.scale j) z)) k) := by
  let t:=SitePowers.dyadic.val j
  let d:=step ⟨r⟩ i.val
  have h : SiteCells.valid (t,z):=pow_ne_zero _ (by decide : (2:ℕ)≠0)
  let vs:=PlacedCells.cellSites.val (d,(t,z))
  have v : vs.map xy=CellRealization.vertices (GeometryAssembly.moveCell r i (interpret (Enumerated.scale j) z)) := by
    change (PlacedCells.cellSites.val _).map xy=_
    rw [PlacedCells.cell_sites _ _ h,GeometryAssembly.sites]
    change (CellRealization.vertices (interpret (SiteLocal.ratio t) z)).map _=_
    rw [show SiteLocal.ratio t=Enumerated.scale j from SitePowers.dyadic_value j]
    apply List.map_congr_left
    intro p _
    change (p.1+((((r+r+4)*i.val:ℕ):ℚ)),p.2)=_
    simp [Separate.shift,two_mul]
  funext k
  change qval (four.val (xs,vs.map pointOut.val)) k=_
  rw [labels]
  change xs.idxOf ((vs.map xy)[k.val]?.getD (0,0))=_
  rw [v,List.getElem?_eq_getElem (by simp [CellRealization.vertices,CellRealization.localSites])]
  rfl

end MostLikelyDelaunay.DictPoint
