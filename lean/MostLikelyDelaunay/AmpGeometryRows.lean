-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SiteSeparated
import MostLikelyDelaunay.Marked

namespace MostLikelyDelaunay.AmpGeometryRows
open LayoutCode LayoutLists SiteFractions MarkCells
open SiteEnsemble (row row_correct)
open GeomTable (key)

abbrev Input := (ℕ×ℕ)×CellOutput

def repeated : Op (ℕ×ℕ) (List Enumerated.Entry) :=
  ((fst.comp SiteSchedule.enumerate).pair (snd.comp LayoutFrameTools.range)).comp
    (fst : Op (List Enumerated.Entry×ℕ) (List Enumerated.Entry)).flatE

theorem list_eq (cap reps : ℕ) : repeated.val (cap,reps)=GeomTable.table (key cap reps) := by
  change (List.range reps).flatMap (fun _=>SiteSchedule.enumerate.val cap)=_
  rw [SiteSchedule.entries,GeomTable.table,GeomTable.key_components]
  induction reps with
  | zero=>rfl
  | succ reps ih=>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    exact congrArg (Enumerated.table cap ++ ·) ih

def indexedEntries := repeated.comp (CellColumns.tag ((0,0,0):Enumerated.Entry))

theorem tagged (cap reps : ℕ) :
    indexedEntries.val (cap,reps)=List.ofFn (fun i : Fin (GeomTable.table (key cap reps)).length=>
      (i.val,(GeomTable.table (key cap reps)).get i)) := by
  change (CellColumns.tag _).val (repeated.val _)=_
  rw [list_eq]
  have h:=CellColumns.tag_values ((0,0,0):Enumerated.Entry) (GeomTable.table (key cap reps)).get
  rw [List.ofFn_get] at h;exact h

theorem copy_entry (cap reps : ℕ) (i : Fin reps) (b : Fin (Enumerated.table cap).length) :
    (indexedEntries.val (cap,reps))[i.val*(Enumerated.table cap).length+b.val]?=
      some (i.val*(Enumerated.table cap).length+b.val,(Enumerated.table cap).get b) := by
  let idx:=GeomTable.copyIdx cap reps i b
  change (indexedEntries.val (cap,reps))[idx.val]?=some (idx.val,_)
  rw [tagged,List.getElem?_eq_getElem (by simp [idx.isLt])]
  simp only [List.getElem_ofFn]
  exact congrArg (fun v=>some (idx.val,v)) (GeomTable.get_copyIdx ..)

def rows : Op Input (List SiteTranslate.Row) := (snd.pair (fst.comp indexedEntries)).comp row.mapE

theorem indexed (cap reps : ℕ) (s : CellOutput) :
    rows.val ((cap,reps),s)=List.ofFn fun i : Fin (GeomTable.table (key cap reps)).length=>
      row.val (s,i.val,(GeomTable.table (key cap reps)).get i) := by
  change ((indexedEntries.val _).map (fun a=>row.val (s,a)))=_
  rw [tagged,List.map_ofFn];rfl

theorem proper_rows (s : CellOutput) (cap reps : ℕ) :
    ∀ r∈rows.val ((cap,reps),s),SiteTranslate.properRow r := by
  rw [indexed];intro r hr;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
  exact (row_correct ..).2

theorem template_rows {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (s : CellOutput) (cap reps : ℕ)
    (cells : ∀ t u : ℚ,s.1.1.map (Marks.interpret t)++s.1.2.map (Marks.interpret u)=CellRealization.records A.D t u) :
    let code:=key cap reps
    (rows.val ((cap,reps),s)).map SiteTranslate.read=
      CellsTranslate.tagged (GeomTable.p raw code) (GeomTable.c raw code) := by
  intro code
  rw [indexed,List.map_ofFn,CellsTranslate.tagged,←List.ofFn_eq_map]
  congr 1;funext i
  let e:=(GeomTable.table code).get i
  let t:=SitePowers.dyadic.val e.1
  let u:=SitePowers.dyadic.val e.2.1
  have eq:((SiteBlock.cells.val ((t,u),s)).map SiteCells.cell)=
      CellRealization.records A.D (GeomTemplate.t i) (GeomTemplate.u i) := by
    change (s.1.1.map (fun z=>(t,z))++s.1.2.map (fun z=>(u,z))).map SiteCells.cell=_
    rw [List.map_append,List.map_map,List.map_map]
    change s.1.1.map (Marks.interpret (SiteLocal.ratio t))++
      s.1.2.map (Marks.interpret (SiteLocal.ratio u))=_
    rw [show SiteLocal.ratio t=GeomTemplate.t i from SitePowers.dyadic_value e.1,
      show SiteLocal.ratio u=GeomTemplate.u i from SitePowers.dyadic_value e.2.1,cells]
  change SiteTranslate.read (row.val (s,i.val,e))=_
  rw [(row_correct s i.val e).1,eq,CellRealizationCost.construction_value,
    GeomTemplate.base A i,GeomTemplate.centres A i]

end MostLikelyDelaunay.AmpGeometryRows
