-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteRadius
import MostLikelyDelaunay.SiteEnsemble
import MostLikelyDelaunay.SiteMarks

namespace MostLikelyDelaunay.SiteSeparated
open WordMachine LayoutCode BinaryOps MarkCells SiteFractions
open Enumerated

abbrev Input:=ℕ×CellOutput
abbrev Output:=(N×(List XY×List XY))×List SiteFields.RawMark

def assemble : Op Input Output :=
  let rs:=SiteEnsemble.rows
  let r:=rs.comp SiteRadius.radius
  let coordinates:=(r.pair rs).comp SiteTranslate.both
  let ms:=((fst.pair r).pair snd.R).comp SiteMarks.allMarks
  (r.pair coordinates).pair ms

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem canonical {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (s : CellOutput) (cap : ℕ)
    (cells : ∀ t u : ℚ, s.1.1.map (Marks.interpret t) ++ s.1.2.map (Marks.interpret u)
      =CellRealization.records A.D t u)
    (marks : ∀ t : ℚ, s.2.map (Marks.interpret t)=List.ofFn
      (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow A.D v))) :
    let out:=assemble.val (cap,s)
    out.1.1.n=Separate.radius (p raw cap) (c raw cap) ∧
    (out.1.2.1.map xy,out.1.2.2.map xy)=(P raw cap,S raw cap) ∧
    out.2.map SiteFields.mark=GeometryMarked.marks A cap ∧
    ∀ m∈out.2,SiteFields.validMark m := by
  dsimp only
  let rs:=SiteEnsemble.rows.val (cap,s)
  have good:=SiteEnsemble.proper_rows s cap
  have read:=SiteEnsemble.template_rows A s cap cells
  have v:=SiteRadius.exact rs good
  rw [show rs.map SiteTranslate.read=_ from read,CellsTranslate.radius_exact] at v
  let r:=Separate.radius (p raw cap) (c raw cap)
  have rad:(SiteRadius.radius.val rs).n=r:=by exact_mod_cast v
  have d:SiteRadius.radius.val rs=⟨r⟩:=congrArg N.mk rad
  change (SiteRadius.radius.val rs).n=r ∧ _ ∧ _
  refine ⟨rad,?_,?_⟩
  · have eq:=SiteTranslate.agrees (SiteRadius.radius.val rs) rs good
    rw [show rs.map SiteTranslate.read=_ from read,rad,CellsTranslate.translated_exact] at eq
    exact eq
  · change (SiteMarks.allMarks.val ((cap,SiteRadius.radius.val rs),s.2)).map SiteFields.mark=
      GeometryMarked.marks A cap ∧
      ∀ m∈SiteMarks.allMarks.val ((cap,SiteRadius.radius.val rs),s.2),SiteFields.validMark m
    rw [d];exact SiteMarks.canonical A s.2 cap marks

theorem coordinates_good (s : CellOutput) (cap : ℕ) :
    let out:=assemble.val (cap,s)
    (∀ p∈out.1.2.1,good p) ∧ (∀ p∈out.1.2.2,good p) :=
  SiteTranslate.both_good _ _ (SiteEnsemble.proper_rows s cap)

end MostLikelyDelaunay.SiteSeparated
