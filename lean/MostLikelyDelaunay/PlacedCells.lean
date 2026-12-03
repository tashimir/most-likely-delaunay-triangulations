-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.SiteSeparated

namespace MostLikelyDelaunay.PlacedCells
open LayoutCode LayoutLists SiteFractions BinaryOps
open SiteCells MarkCells Enumerated SitePowers
open SiteTranslate (move move_val)

def cellSites : Op (N×Data) (List XY) := (fst.pair (snd.comp (verticesCode native))).comp move.mapE
def shiftX (d : N) (p : GridCurves.Point) : GridCurves.Point := (p.1+d.n,p.2)

theorem cell_sites (d : N) (a : Data) (ok : valid a) :
    (cellSites.val (d,a)).map xy=(CellRealization.vertices (cell a)).map (shiftX d) := by
  let xs:=(verticesCode native).val a
  obtain ⟨v,g⟩:=four native a ok
  change (xs.map (fun p=>move.val (d,p))).map xy=_
  rw [←v,List.map_map,List.map_map]
  exact List.map_congr_left fun p hp=>(move_val d p (g p hp)).2

abbrev Group := List (List XY)
abbrev Input := (N×CellOutput)×(ℕ×Entry)
def group : Op Input Group :=
  let step:=anum (anum fst.L fst.L) (konst (N.mk 4))
  let shift:=mnum native step (snd.L.comp MarkAxis.binary)
  let ts:=(snd.R.L.comp dyadic).pair (snd.R.R.L.comp dyadic)
  let cs:=(ts.pair fst.R).comp SiteBlock.cells
  (shift.pair cs).comp cellSites.mapE

def groups : Op (ℕ×CellOutput) (List Group) :=
  let rs:=SiteEnsemble.rows
  let r:=rs.comp SiteRadius.radius
  let keys:=fst.comp (SiteSchedule.enumerate.comp (CellColumns.tag ((0,0,0):Entry)))
  ((r.pair snd).pair keys).comp group.mapE

theorem group_value (r : N) (s : CellOutput) (i : ℕ) (e : Entry) :
    (group.val ((r,s),i,e)).map (List.map xy)=
      (s.1.1.map (Marks.interpret (scale e.1))++s.1.2.map (Marks.interpret (scale e.2.1))).map
        (fun c=>(CellRealization.vertices c).map (shiftX ⟨(r.n+r.n+4)*i⟩)) := by
  let t:=dyadic.val e.1
  let u:=dyadic.val e.2.1
  let x:N:=⟨(r.n+r.n+4)*i⟩
  change ((s.1.1.map (fun c=>(t,c))++s.1.2.map (fun c=>(u,c))).map (fun c=>cellSites.val (x,c))).map (List.map xy)=_
  simp only [List.map_append,List.map_map,Function.comp_def]
  apply congrArg₂ List.append
  · apply List.map_congr_left;intro z _
    rw [cell_sites _ _ (by exact pow_ne_zero _ (by decide : (2:ℕ)≠0))]
    exact congrArg (fun v=>(CellRealization.vertices (Marks.interpret v z)).map (shiftX x)) (dyadic_value e.1)
  · apply List.map_congr_left;intro z _
    rw [cell_sites _ _ (by exact pow_ne_zero _ (by decide : (2:ℕ)≠0))]
    exact congrArg (fun v=>(CellRealization.vertices (Marks.interpret v z)).map (shiftX x)) (dyadic_value e.2.1)

def expected {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw) (cap : ℕ) :=
  let r:=Separate.radius (p raw cap) (c raw cap)
  List.ofFn fun i : CandidateTemplate.Block cap=>
    (CellRealization.records A.D (CandidateTemplate.t i) (CandidateTemplate.u i)).map
      (fun cell=>(CellRealization.vertices cell).map (Separate.shift r i))

theorem canonical {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (s : CellOutput) (cap : ℕ)
    (cells : ∀ t u : ℚ,s.1.1.map (Marks.interpret t)++s.1.2.map (Marks.interpret u)=CellRealization.records A.D t u) :
    (groups.val (cap,s)).map (List.map (List.map xy))=expected A cap := by
  let rs:=SiteEnsemble.rows.val (cap,s)
  let r:=Separate.radius (p raw cap) (c raw cap)
  have v:=SiteRadius.exact rs (SiteEnsemble.proper_rows s cap)
  rw [show rs.map SiteTranslate.read=_ from SiteEnsemble.template_rows A s cap cells,CellsTranslate.radius_exact] at v
  have rr : (SiteRadius.radius.val rs).n=r :=by exact_mod_cast v
  let es:=CellColumns.tag ((0,0,0):Entry)
  have et:=CellColumns.tag_values ((0,0,0):Entry) (table cap).get
  rw [List.ofFn_get] at et
  change ((es.val (SiteSchedule.enumerate.val cap)).map (fun k=>group.val ((SiteRadius.radius.val rs,s),k))).map _=_
  rw [SiteSchedule.entries,show es.val (table cap)=_ from et,List.map_ofFn,List.map_ofFn]
  unfold expected
  apply congrArg List.ofFn;funext i
  change (group.val ((SiteRadius.radius.val rs,s),i.val,(table cap).get i)).map (List.map xy)=_
  rw [group_value,cells]
  apply List.map_congr_left;intro cell _
  apply List.map_congr_left;intro pt _
  change (pt.1+((((SiteRadius.radius.val rs).n+(SiteRadius.radius.val rs).n+4)*i.val:ℕ):ℚ),pt.2)=_
  rw [rr]
  simp [r,Separate.shift,two_mul]

theorem four_per_cell {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (cap : ℕ) {block leaf} (hb:block∈expected A cap) (hc:leaf∈block) : leaf.length=4 := by
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hb
  obtain ⟨cell,_,rfl⟩:=List.mem_map.mp hc
  simp [CellRealization.vertices,CellRealization.localSites]

end MostLikelyDelaunay.PlacedCells
