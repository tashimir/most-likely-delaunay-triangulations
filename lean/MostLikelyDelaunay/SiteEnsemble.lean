-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteBlock
import MostLikelyDelaunay.SiteSchedule
import MostLikelyDelaunay.SiteTranslate
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.CellColumns
import MostLikelyDelaunay.CandidateTemplate

namespace MostLikelyDelaunay.SiteEnsemble
open WordMachine LayoutCode LayoutLists BinaryOps
open SiteFractions MarkCells Enumerated

private def tagged := CellColumns.tag ((0,0,0):Entry)
private def pairScale : Op Entry (SiteLocal.Ratio × SiteLocal.Ratio) :=
  (fst.comp SitePowers.dyadic).pair (snd.L.comp SitePowers.dyadic)

def row : Op (CellOutput × (ℕ × Entry)) SiteTranslate.Row :=
  (snd.L.comp MarkAxis.binary).pair (((snd.R.comp pairScale).pair fst).comp SiteBlock.siteAndCentres)

def rows : Op (ℕ × CellOutput) (List SiteTranslate.Row) :=
  (snd.pair (fst.comp (SiteSchedule.enumerate.comp tagged))).comp row.mapE

theorem indexed (cap : ℕ) (s : CellOutput) :
    rows.val (cap,s)=List.ofFn fun i : Fin (table cap).length=>
      row.val (s,i.val,(table cap).get i) := by
  change ((tagged.val (SiteSchedule.enumerate.val cap)).map fun v=>row.val (s,v))=_
  rw [SiteSchedule.entries]
  let xs:=table cap
  have h:=CellColumns.tag_values ((0,0,0):Entry) xs.get
  rw [List.ofFn_get] at h
  rw [show tagged.val (table cap)=_ from h,List.map_ofFn]
  rfl

theorem row_correct (s : CellOutput) (i : ℕ) (e : Entry) :
    let ps:=row.val (s,i,e)
    let t:=SitePowers.dyadic.val e.1
    let u:=SitePowers.dyadic.val e.2.1
    SiteTranslate.read ps=((i:ℚ),CellRealizationCost.construction.val
      ((SiteBlock.cells.val ((t,u),s)).map SiteCells.cell)) ∧
    SiteTranslate.properRow ps := by
  let t:=SitePowers.dyadic.val e.1
  let u:=SitePowers.dyadic.val e.2.1
  have ht:t.2.n≠0:=pow_ne_zero _ (by decide : (2:ℕ)≠0)
  have hu:u.2.n≠0:=pow_ne_zero _ (by decide : (2:ℕ)≠0)
  have ⟨a,b⟩:=SiteBlock.protected_lists t u s ht hu
  exact ⟨congrArg (Prod.mk (i:ℚ)) a,b⟩

theorem proper_rows (s : CellOutput) (cap : ℕ) :
    ∀ r∈rows.val (cap,s),SiteTranslate.properRow r := by
  rw [indexed];intro r h
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  exact (row_correct ..).2

theorem template_rows {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (s : CellOutput) (cap : ℕ)
    (cells : ∀ t u : ℚ, s.1.1.map (Marks.interpret t) ++ s.1.2.map (Marks.interpret u)
      =CellRealization.records A.D t u) :
    (rows.val (cap,s)).map SiteTranslate.read =
      CellsTranslate.tagged (p raw cap) (c raw cap) := by
  rw [indexed,List.map_ofFn,CellsTranslate.tagged,←List.ofFn_eq_map]
  congr 1;funext i
  let e:=(table cap).get i
  let t:=SitePowers.dyadic.val e.1
  let u:=SitePowers.dyadic.val e.2.1
  have eq:((SiteBlock.cells.val ((t,u),s)).map SiteCells.cell)=
      CellRealization.records A.D (CandidateTemplate.t i) (CandidateTemplate.u i) := by
    change (s.1.1.map (fun z=>(t,z))++s.1.2.map (fun z=>(u,z))).map SiteCells.cell=_
    rw [List.map_append,List.map_map,List.map_map]
    change s.1.1.map (Marks.interpret (SiteLocal.ratio t))++
      s.1.2.map (Marks.interpret (SiteLocal.ratio u))=_
    rw [show SiteLocal.ratio t=CandidateTemplate.t i from SitePowers.dyadic_value e.1,
      show SiteLocal.ratio u=CandidateTemplate.u i from SitePowers.dyadic_value e.2.1,cells]
  change SiteTranslate.read (row.val (s,i.val,e))=_
  rw [(row_correct s i.val e).1,eq,CellRealizationCost.construction_value,
    CandidateTemplate.base A i,CandidateTemplate.centres A i]

end MostLikelyDelaunay.SiteEnsemble
