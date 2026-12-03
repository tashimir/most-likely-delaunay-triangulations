-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.AmpGeometryMarks

namespace MostLikelyDelaunay.AmpGeometry
open WordMachine LayoutCode BinaryOps MarkCells SiteFractions
open GeomTable

abbrev Input:=(ℕ×ℕ)×CellOutput
abbrev Output:=(N×(List XY×List XY))×List SiteFields.RawMark

def assemble : Op Input Output :=
  let rs:=AmpGeometryRows.rows
  let r:=rs.comp SiteRadius.radius
  let coordinates:=(r.pair rs).comp SiteTranslate.both
  let ms:=((fst.pair r).pair snd.R).comp AmpGeometryMarks.allMarks
  (r.pair coordinates).pair ms

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem canonical {raw : List GridEdgeListProducer.Arc} (A : CandidateTemplate.Template raw)
    (s : CellOutput) (cap reps : ℕ)
    (cells : ∀ t u : ℚ, s.1.1.map (Marks.interpret t) ++ s.1.2.map (Marks.interpret u)
      =CellRealization.records A.D t u)
    (marks : ∀ t : ℚ, s.2.map (Marks.interpret t)=List.ofFn
      (fun v=>CycleRecords.cycleRecord t (Probability.designatedRow A.D v))) :
    let out:=assemble.val ((cap,reps),s)
    out.1.1.n=Separate.radius (p raw (key cap reps)) (c raw (key cap reps)) ∧
    (out.1.2.1.map xy,out.1.2.2.map xy)=(P raw (key cap reps),S raw (key cap reps)) ∧
    out.2.map SiteFields.mark=Marked.marks A (key cap reps) ∧
    ∀ m∈out.2,SiteFields.validMark m := by
  dsimp only
  let rs:=AmpGeometryRows.rows.val ((cap,reps),s)
  have good:=AmpGeometryRows.proper_rows s cap reps
  have read:=AmpGeometryRows.template_rows A s cap reps cells
  have v:=SiteRadius.exact rs good
  rw [show rs.map SiteTranslate.read=_ from read,CellsTranslate.radius_exact] at v
  let r:=Separate.radius (p raw (key cap reps)) (c raw (key cap reps))
  have rad:(SiteRadius.radius.val rs).n=r:=by exact_mod_cast v
  have d:SiteRadius.radius.val rs=⟨r⟩:=congrArg N.mk rad
  change (SiteRadius.radius.val rs).n=r ∧ _ ∧ _
  refine ⟨rad,?_,?_⟩
  · have eq:=SiteTranslate.agrees (SiteRadius.radius.val rs) rs good
    rw [show rs.map SiteTranslate.read=_ from read,rad,CellsTranslate.translated_exact] at eq
    exact eq
  · change (AmpGeometryMarks.allMarks.val (((cap,reps),SiteRadius.radius.val rs),s.2)).map SiteFields.mark=
      Marked.marks A (key cap reps) ∧
      ∀ m∈AmpGeometryMarks.allMarks.val (((cap,reps),SiteRadius.radius.val rs),s.2),SiteFields.validMark m
    rw [d];exact AmpGeometryMarks.canonical A s.2 cap reps marks

theorem coordinates_good (s : CellOutput) (cap reps : ℕ) :
    let out:=assemble.val ((cap,reps),s)
    (∀ p∈out.1.2.1,good p) ∧ (∀ p∈out.1.2.2,good p) :=
  SiteTranslate.both_good _ _ (AmpGeometryRows.proper_rows s cap reps)

end MostLikelyDelaunay.AmpGeometry
