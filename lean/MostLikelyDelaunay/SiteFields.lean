-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteCells
import MostLikelyDelaunay.GeometryFieldCost

namespace MostLikelyDelaunay.SiteFields
open WordMachine LayoutCode LayoutLists BinaryOps
open SiteFractions SiteCells GeometryFieldCost
open GeometryFields (rayQ)

abbrev RawMark := Data × Frac
abbrev RawRow := XY × XY
def mark (m : RawMark) : Mark := (cell m.1,val m.2)
def validMark (m : RawMark) := valid m.1 ∧ proper m.2
def readRow (r : RawRow) : Row := (xy r.1,xy r.2)
def validRow (r : RawRow) := good r.1 ∧ good r.2

variable {α : Type} [Rep α]
def scaleXY (s : Op α Frac) (p : Op α XY) := (mulF native s p.L).pair (mulF native s p.R)

theorem scaled (s : Op α Frac) (p : Op α XY) (a : α) (hs : proper (s.val a)) (hp : good (p.val a)) :
    good ((scaleXY s p).val a) ∧ xy ((scaleXY s p).val a)=val (s.val a) • xy (p.val a) :=
  ⟨⟨(mul_ok ..).2 ⟨hs,hp.1⟩,(mul_ok ..).2 ⟨hs,hp.2⟩⟩,
    Prod.ext (mul_val ..) (mul_val ..)⟩

def rowCode : Op RawMark RawRow := (fst.comp (lastSite native)).pair (scaleXY snd (fst.comp (radial native)))

private theorem radial_ray (a : Data) :
    CellRealization.rotate (cell a).dir (CellRealization.fourth (cell a).shape (cell a).t)=rayQ (cell a) 3 := by
  let o:=CellRealization.centre (cell a).pos
  let u:=CellRealization.rotate (cell a).dir (CellRealization.fourth (cell a).shape (cell a).t)
  change u=(o.1+u.1,o.2+u.2)-o
  ext <;> change _ = _ + _ - _ <;> ring

theorem row_correct (m : RawMark) (hm : validMark m) :
    validRow (rowCode.val m) ∧ readRow (rowCode.val m)=row (mark m).1 (mark m).2 := by
  have hd:=last_correct native m.1 hm.1
  have hr:=radial_correct native m.1 hm.1
  have hs:=scaled (snd : Op RawMark Frac) (fst.comp (radial native)) m hm.2 hr.1
  refine ⟨⟨hd.1,hs.1⟩,Prod.ext hd.2 (hs.2.trans ?_)⟩
  exact congrArg (fun p : GridCurves.Point => val m.2 • p) (hr.2.trans (radial_ray _))

private def matchOp : Op (XY×RawRow) (List XY) :=
  let xeq:=eqF native fst.L snd.L.L
  let yeq:=eqF native fst.R snd.L.R
  let singleton:=(snd.R.pair (konst [])).comp cons
  branch xeq (branch yeq singleton (konst [])) (konst [])

private theorem match_value (p : XY) (r : RawRow) (hp : good p) (hr : good r.1) :
    matchOp.val (p,r)=if xy p=xy r.1 then [r.2] else [] := by
  have hx:=eq_val native (fst.L : Op (XY×RawRow) Frac) snd.L.L (p,r) hp.1 hr.1
  have hy:=eq_val native (fst.R : Op (XY×RawRow) Frac) snd.L.R (p,r) hp.2 hr.2
  change (if (eqF native (fst.L : Op (XY×RawRow) Frac) snd.L.L).val (p,r) then
    (if (eqF native (fst.R : Op (XY×RawRow) Frac) snd.L.R).val (p,r) then [r.2] else []) else [])=_
  simp only [hx,hy,decide_eq_true_eq]
  change (if val p.1=val r.1.1 then (if val p.2=val r.1.2 then [r.2] else []) else [])=_
  by_cases x:val p.1=val r.1.1 <;> by_cases y:val p.2=val r.1.2 <;>
    simp_all [xy,Prod.ext_iff]

def zero : XY := (whole 0 0,whole 0 0)
def offset : Op (XY×List RawRow) XY := matchOp.flatE.comp (LayoutIndex.hd zero)

private theorem picks (p : XY) (rs : List RawRow) (hp : good p) (hrs : ∀ r∈rs,validRow r) :
    good (offset.val (p,rs)) ∧ xy (offset.val (p,rs))=GeometryFieldCost.lookup (rs.map readRow) (xy p) := by
  induction rs with
  | nil=>exact ⟨⟨whole_ok 0 0,whole_ok 0 0⟩,show xy zero=(0,0) by simp [xy,zero]⟩
  | cons r rs ih=>
    have hr:=hrs r (by simp)
    have rem:=ih (fun b hb=>hrs b (by simp [hb]))
    change good ((matchOp.val (p,r)++rs.flatMap (fun i=>matchOp.val (p,i))).headD zero) ∧
      xy ((matchOp.val (p,r)++rs.flatMap (fun i=>matchOp.val (p,i))).headD zero)=_
    rw [match_value p r hp hr.1]
    by_cases e:xy p=xy r.1
    · simp [e,GeometryFieldCost.lookup,readRow]; exact hr.2
    · simpa [e,GeometryFieldCost.lookup,readRow,offset,Op.comp,Op.flatE,LayoutIndex.hd] using rem

abbrev Input := (Frac × List RawMark) × List XY
private def applyOne : Op ((Frac×List RawRow)×XY) XY :=
  let off:=(snd.pair fst.R).comp offset
  shiftXY native snd (scaleXY fst.L off)
def machineCode : Op Input (List XY) :=
  let rs:=fst.R.comp (OpMap rowCode)
  (((fst.L).pair rs).pair snd).comp applyOne.mapE

theorem values (σ : Frac) (ms : List RawMark) (ps : List XY) (hs : proper σ)
    (hm : ∀ m∈ms,validMark m) (hp : ∀ p∈ps,good p) :
    let out:=machineCode.val ((σ,ms),ps)
    out.map xy=GeometryFieldCost.code.val (ps.map xy,ms.map mark,val σ) ∧ ∀ p∈out,good p := by
  let rs:=ms.map rowCode.val
  have rows (r) (h:r∈rs) : validRow r := by
    obtain ⟨m,hm',rfl⟩:=List.mem_map.mp h;exact (row_correct m (hm m hm')).1
  have er : rs.map readRow=(ms.map mark).map (fun m=>row m.1 m.2) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun m h=>(row_correct m (hm m h)).2
  let f (p : XY) := applyOne.val ((σ,rs),p)
  have step (p : XY) (h:p∈ps) : good (f p) ∧ xy (f p)=xy p+val σ • GeometryFieldCost.lookup (rs.map readRow) (xy p) := by
    have offt:=picks p rs (hp p h) rows
    let get : Op ((Frac×List RawRow)×XY) XY := (snd.pair fst.R).comp offset
    let scale:=scaleXY (fst.L : Op ((Frac×List RawRow)×XY) Frac) get
    have sd:=scaled (fst.L : Op ((Frac×List RawRow)×XY) Frac) get ((σ,rs),p) hs offt.1
    have d:=shift_value native snd scale ((σ,rs),p) (hp p h) sd.1
    refine ⟨d.1,d.2.trans ?_⟩
    change xy p+xy (scale.val ((σ,rs),p))=_
    rw [sd.2]
    exact congrArg (fun z : GridCurves.Point=>xy p+val σ • z) offt.2
  change (ps.map f).map xy=_ ∧ ∀ p∈ps.map f,good p
  constructor
  · rw [GeometryFieldCost.evaluated,List.map_map,List.map_map,←er]
    exact List.map_congr_left fun p h=>(step p h).2
  · intro y hy
    obtain ⟨p,h,rfl⟩:=List.mem_map.mp hy
    exact (step p h).1

theorem computed (σ : Frac) (ms : List RawMark) (ps : List XY) (hs : proper σ)
    (hm : ∀ m∈ms,validMark m) (hp : ∀ p∈ps,good p) :
    ∃ out : List XY,(execute machineCode.tm (enc ((σ,ms),ps)) []).val=enc out ∧
      out.map xy=GeometryFieldCost.code.val (ps.map xy,ms.map mark,val σ) ∧ ∀ p∈out,good p :=
  ⟨_,machineCode.run _,values σ ms ps hs hm hp⟩

theorem bit_cost : ∃ C k : ℕ,∀ w : Word,
    (execute machineCode.tm w []).val.length+(execute machineCode.tm w []).cost≤C*(w.length+1)^k := by
  obtain ⟨C,k,h⟩:=WordMachine.cost machineCode.tm
  exact ⟨C,k,fun w=>by simpa using h w []⟩

end MostLikelyDelaunay.SiteFields
