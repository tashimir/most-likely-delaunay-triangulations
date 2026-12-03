-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ShapeData

namespace MostLikelyDelaunay.GraphShape
open BarOutline FaceCost BitArithmeticWords GridEdgeListProducer GridSparseLabels GridSparseLabelBits
open GridSparsePipeline SingleConstruction ShapePrefix ShapeData PolynomialBounds
open scoped DictPrimitives

structure Graph where
  raw : List Arc
  degree : Degree raw
  simple : Simple raw
  planar : Planar raw

def bits (g : Graph) := inputBits g.raw
def template (g : Graph) := Canonical.template g.raw g.degree g.simple g.planar

def unpack (ds : List ℕ) (m : ℕ) (x : Layout) : Meter Shape :=
  let r:=prefixRows ds.length m x
  let data : Grouped:=(ds,r.val.1.1.map Prod.fst,r.val.2)
  ⟨pack.val data,r.cost+4*width data+pack.cost data+4⟩

def run (raw : List Arc) : Meter Shape :=
  let L:=compress raw
  let d:=GridSparseEndToEnd.construct raw (1/8) (1/8)
  let hdr:=10*(raw.length+L.val.1.length+1)^2
  match d.val with
  | none=>⟨([],[]),d.cost+L.cost+hdr+2⟩
  | some r=>
    let result:=unpack L.val.1 raw.length r.layout
    ⟨result.val,result.cost+d.cost+L.cost+hdr+2⟩

private def sizeBound (A k C j : ℕ) : FaceCost.P :=
  let b:=FaceCost.P.plus .var (.k 1)
  let c:=FaceCost.P.times (.k C) (powP (.plus .var (.k (width (1/8:ℚ)+width (1/8:ℚ)+11))) j)
  .plus (.plus (.comp pack.cap sourceP) (.times (.k 4) sourceP))
    (.plus (.plus (.times (.k A) (powP b k)) c)
      (.plus (.times (.k 50) (powP b 3)) (.plus (.times (.k 10) (powP (.plus (.times (.k 3) .var) (.k 1)) 2)) (.k 6))))

private theorem certificate : ∃ p : FaceCost.P, ∀ g : Graph,
    (run g.raw).val=target g.raw (template g).D ∧ width (run g.raw).val+(run g.raw).cost≤p.atN (bits g) := by
  have q : 0<(1/8:ℚ) ∧ (1/8:ℚ)<1/4 := by norm_num
  obtain ⟨A,k,work⟩:=checked_cell_time (1/8) (1/8) q q
  obtain ⟨C,j,draw⟩:=GridSparseEndToEnd.contact_layout_and_completion
  refine ⟨sizeBound A k C j,?_⟩
  intro g
  let raw:=g.raw
  let I:=inputBits raw
  let ds:=names raw
  let es:=encoded raw
  let D:=(template g).D
  let cube:=(GridSparseLabels.cubic_iff es).2 (GridSparseLabels.input_degree raw g.degree)
  obtain ⟨r,ok,cert,time⟩:=draw raw q q g.degree g.simple g.planar
  obtain ⟨out,done,_,_,_,layout,_⟩:=cert
  have same : D=PlaneLayoutDrawing.bars (PlaneLayoutGrid.drawing out.grid) :=
    canonical_bars g.degree g.simple g.planar done
  have dg:=RoutingInput.degree_preserved (template g).rep cube
  have eqn:=input_fits raw
  have enc:=compressed raw
  have val:=prefix_value out.grid (out.labels ▸ cube)
  rw [←same] at val
  let R:=prefixRows ds.length raw.length r.layout
  have sizeR : (prefixRows ds.length raw.length r.layout).cost≤A*(I+1)^k := by
    rw [layout,←eqn.2.2]
    have w:=(work es out done cube).2.2.2.2
    have m : es.length≤I:=eqn.2.2.le.trans eqn.1
    exact (prefix_cost _ _ _).trans ((show (PlaneLayoutFromGrid.run ds.length es.length (PlaneLayoutGridTables.input out.grid) (1/8) (1/8)).cost≤A*(es.length+1)^k by dsimp only [ds];omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right m 1) k)))
  have shape : (ds,R.val.1.1.map Prod.fst,R.val.2)=grouped ds D := by
    dsimp only [R];rw [layout,←eqn.2.2,val]
    simp [grouped,starts,List.map_ofFn,Function.comp_def]
    rfl
  have pc:=pack.valid (grouped ds D)
  have groupW:=grouped_width raw D dg
  have prep:=pc.trans (pack.cap.monotone groupW)
  have ud:(unpack ds raw.length r.layout).val=target raw D := by
    change pack.val (ds,R.val.1.1.map Prod.fst,R.val.2)=_
    rw [shape];exact pack_exact raw D
  have uc : width (unpack ds raw.length r.layout).val+(unpack ds raw.length r.layout).cost≤
      pack.cap.atN (sourceP.atN I)+4*sourceP.atN I+A*(I+1)^k+4 := by
    change width (pack.val (ds,R.val.1.1.map Prod.fst,R.val.2))+(R.cost+4*width (ds,R.val.1.1.map Prod.fst,R.val.2)+pack.cost _+4)≤_
    rw [shape]; change R.cost≤_ at sizeR
    change width (grouped ds D)≤sourceP.atN I at groupW
    change width (pack.val (grouped ds D))+pack.cost (grouped ds D)≤pack.cap.atN (sourceP.atN I) at prep
    omega
  have exec := show run raw=⟨(unpack ds raw.length r.layout).val,(unpack ds raw.length r.layout).cost+
    (GridSparseEndToEnd.construct raw (1/8) (1/8)).cost+(compress raw).cost+10*(raw.length+ds.length+1)^2+2⟩ by
    simp only [run,enc.1,ok,ds]
  have hdr:=Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (show raw.length+ds.length+1≤3*I+1 by
    have nd:ds.length≤2*I:=eqn.2.1
    have nr:raw.length≤I:=eqn.1
    omega) 2)
  have ct:=enc.2
  change _≤50*(I+1)^3 at ct
  change _≤C*(I+width (1/8:ℚ)+width (1/8:ℚ)+10+1)^j at time
  rw [show I+width (1/8:ℚ)+width (1/8:ℚ)+10+1=I+(width (1/8:ℚ)+width (1/8:ℚ)+11) by omega] at time
  change (run raw).val=_ ∧ width (run raw).val+(run raw).cost≤(sizeBound A k C j).atN I
  rw [exec]; refine ⟨ud,?_⟩
  simp only [sizeBound,FaceCost.P.atN,powP_at]
  omega

theorem evaluated (g : Graph) : (run g.raw).val=target g.raw (template g).D := by
  obtain ⟨_,h⟩:=certificate;exact (h g).1

theorem polynomial : Bound bits (fun g=>width (run g.raw).val+(run g.raw).cost) := by
  obtain ⟨p,h⟩:=certificate;exact ⟨p,fun g=>(h g).2⟩

end MostLikelyDelaunay.GraphShape
