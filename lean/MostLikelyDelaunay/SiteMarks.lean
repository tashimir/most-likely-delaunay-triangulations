-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteFields
import MostLikelyDelaunay.SiteSchedule
import MostLikelyDelaunay.CellColumns
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.GeometryMarked

namespace MostLikelyDelaunay.SiteMarks
open WordMachine LayoutCode LayoutLists BinaryOps
open SiteFractions Marks SiteCells SiteFields
open SitePowers Enumerated

def shiftTag : Op (N×Tagged) Tagged :=
  let old:=(snd.L.L : Op (N×Tagged) Zed)
  let x:=((old.L.pair fst).comp plus).pair old.R
  (x.pair snd.L.R).pair snd.R

def shifted (dx : ℕ) (c : CellRealization.Cell) : CellRealization.Cell :=
  {c with pos:=(c.pos.1+dx,c.pos.2)}

theorem shifted_val (d : N) (q : Tagged) (t : ℚ) :
    interpret t (shiftTag.val (d,q))=shifted d.n (interpret t q) := by
  have eq : integer (((⟨q.1.1.1.n+d.n⟩:N),q.1.1.2))=integer q.1.1+d.n := by
    unfold integer;push_cast;ring
  exact congrArg (fun x : ℤ=>CellRealization.Cell.mk (x,integer q.1.2) q.2.1 q.2.2 t) eq

abbrev Params:=N × (SiteLocal.Ratio × Frac)
abbrev Data:= (N × List Tagged) × (ℕ × Entry)

def emit : Op (Params × Tagged) RawMark :=
  (fst.R.L.pair ((fst.L.pair snd).comp shiftTag)).pair fst.R.R

def oneBlock : Op Data (List RawMark) :=
  let d:=mnum native (anum fst.L (konst (N.mk 2))) (snd.L.comp MarkAxis.binary)
  let pars:=d.pair ((snd.R.L.comp dyadic).pair (snd.R.comp field))
  (pars.pair fst.R).comp emit.mapE

private def tagged:=CellColumns.tag ((0,0,0):Entry)
def allMarks : Op ((ℕ×N)×List Tagged) (List RawMark) :=
  ((fst.R.pair snd).pair (fst.L.comp (SiteSchedule.enumerate.comp tagged))).comp oneBlock.flatE

theorem one_exact (r : N) (ts : List Tagged) (i : ℕ) (e : Entry) :
    let out:=oneBlock.val ((r,ts),i,e)
    out.map mark=ts.map (fun q=>(shifted ((r.n+2)*i) (interpret (scale e.1) q),
      FieldGrid.field (FieldGrid.dyadicStart (args e)) e.2.2)) ∧ ∀ b∈out,validMark b := by
  let f:=SitePowers.field.val e
  let t:=dyadic.val e.1
  let dx:N:=⟨(r.n+2)*i⟩
  let make (q : Tagged):RawMark:=((t,shiftTag.val (dx,q)),f)
  change (ts.map make).map mark=_ ∧ ∀ b∈ts.map make,validMark b
  constructor
  · rw [List.map_map];apply List.map_congr_left;intro q _
    apply Prod.ext
    · change interpret (SiteLocal.ratio t) (shiftTag.val (dx,q))=_
      rw [shifted_val,show SiteLocal.ratio t=scale e.1 from dyadic_value e.1]
    · exact (field_value e).2
  · intro b hb
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hb
    exact ⟨pow_ne_zero _ (by decide : (2:ℕ)≠0),(field_value e).1⟩

theorem mark_list (r : N) (ts : List Tagged) (cap : ℕ) :
    allMarks.val ((cap,r),ts)=(List.ofFn fun i : Fin (table cap).length=>
      (i.val,(table cap).get i)).flatMap (fun b=>oneBlock.val ((r,ts),b)) := by
  change (tagged.val (SiteSchedule.enumerate.val cap)).flatMap _=_
  rw [SiteSchedule.entries]
  have h:=CellColumns.tag_values ((0,0,0):Entry) (table cap).get
  rw [List.ofFn_get] at h
  rw [show tagged.val (table cap)=_ from h]
  rfl

theorem canonical {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (ts : List Tagged) (cap : ℕ) (ids : ∀ t : ℚ,ts.map (interpret t)=List.ofFn
      (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow A.D v))) :
    let r:=Separate.radius (p raw cap) (c raw cap)
    let out:=allMarks.val ((cap,⟨r⟩),ts)
    out.map mark=GeometryMarked.marks A cap ∧ ∀ b∈out,validMark b := by
  dsimp only
  let r:=Separate.radius (p raw cap) (c raw cap)
  have win (v) : Probability.window A.D (Probability.marked A.D A.contacts v)=
      Probability.designatedRow A.D v := by unfold Probability.marked;exact Probability.recover ..
  rw [mark_list]
  constructor
  · rw [List.map_flatMap,GeometryMarked.marks]
    let blocks:=List.ofFn (id : CandidateTemplate.Block cap→_)
    change (List.ofFn _).flatMap _=blocks.flatMap _
    rw [show (List.ofFn fun i : Fin (table cap).length=>(i.val,(table cap).get i))=
      blocks.map (fun i=>(i.val,(table cap).get i)) by simp [blocks,List.map_ofFn],List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    rw [(one_exact ⟨r⟩ ts i.val ((table cap).get i)).1]
    let f : CellRealization.Cell → GeometryFieldCost.Mark := fun c=>
      (shifted ((r+2)*i.val) c,CandidateTemplate.field i)
    change ts.map (fun q=>f (interpret (CandidateTemplate.t i) q))=_
    rw [show ts.map (fun q=>f (interpret (CandidateTemplate.t i) q))=
      (ts.map (interpret (CandidateTemplate.t i))).map f by rw [List.map_map];rfl,ids,List.map_ofFn]
    congr 1;funext v
    change f (CycleRecords.cycleRecord (CandidateTemplate.t i) (Probability.designatedRow A.D v))=_
    rw [←win v]
    change (shifted ((r+2)*i.val) _,_)= (GeometryAssembly.moveCell r i _,_)
    simp [shifted,GeometryAssembly.moveCell,GeometryMarked.markedCell,Probability.actualCell]
  · intro b hb
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hb
    exact (one_exact ⟨r⟩ ts i.1 i.2).2 b hi

end MostLikelyDelaunay.SiteMarks
