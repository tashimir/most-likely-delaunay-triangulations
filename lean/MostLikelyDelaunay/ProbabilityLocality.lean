-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityTransport
import MostLikelyDelaunay.GeometryRays
import MostLikelyDelaunay.CellReading

open MeasureTheory
open scoped InnerProductSpace
namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility CellRealization GridCurves
open Separate (Family radius)
open GeometryAssembly (moveCell)
open GeometryLabels (site Chart Label)
open GeometryRays (slot)
open SiteProjection (state)

variable {n m k : ℕ} (D : Bars n m) (H : GridCellContactModel.Contacts D)
    (t u : Fin k→ℚ) (ps cs : Family k) (base : ∀ b,ps b=allSites (records D (t b) (u b)))
    (ready : ∀ b,DrawingToCells.CompletionInput (ps b) (cs b))
    (chart : ∀ b q, Chart (finalSites ps cs) (moveCell (radius ps cs) b (actualCell D (t b) (u b) q)))

theorem global_reads (b : Fin k) (q : Cells D) (i : Fin 4) :
    globalLabel D t u ps cs base ready b (slot H q i) = (chart b q).vertex i :=
  global_reads_at D t u ps cs base ready chart b q i _ (GeometryRays.point_eq D H _ _ q i)

theorem locality (field : Fin k→ℝ) (b : Fin k) (q : Cells D)
    (x y : Label (finalSites ps cs)→ℂ)
    (agree : ∀ j∈CellReading.support chart b q,x j=y j) :
    let test := Pattern.readout
      (CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycle D (t b)) (marked D H) (-(field b))))
      (bridges D H (u b))
    let f := fun (z : Label (finalSites ps cs)→ℂ) => test (state (globalLabel D t u ps cs base ready b)
      (fun a d => inner ℝ (directionAt D (t b) (u b) a) d) z) q
    f x=f y := by
  let lab:=globalLabel D t u ps cs base ready b
  have four (i : Fin 4) : x (lab (slot H q i))=y (lab (slot H q i)) := by
    apply agree
    rw [show lab _=_ from global_reads D H t u ps cs base ready chart b q i]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  cases q with
  | inl p =>
    have a:=four 0; have c:=four 1; have e:=four 2; have d:=four 3
    change x (lab (.inl (.inl p)))=y (lab (.inl (.inl p))) at a
    change x (lab (.inl (.inl ⟨p.1,pred p.2⟩)))=y (lab (.inl (.inl ⟨p.1,pred p.2⟩))) at c
    change x (lab (.inl (.inr p)))=y (lab (.inl (.inr p))) at e
    change x (lab (.inr (.inl p)))=y (lab (.inr (.inl p))) at d
    apply congrArg (fun v : ℝ => if 0<v then true else false)
    dsimp only [Pattern.value,Sum.elim_inl,SiteProjection.state,SiteProjection.pack,
      BlockLaw.level,CycleMarginals.flatten,NonconstantBlock.fieldCycles,FieldResponse.withField,cycle]
    rw [a,c,e,d]
  | inr p =>
    have a:=four 0; have c:=four 1; have e:=four 2; have d:=four 3
    change x (lab (.inr (.inr (.inl p))))=y (lab (.inr (.inr (.inl p)))) at a
    change x (lab (.inl (.inr (onEdge D H p .lower))))=y (lab (.inl (.inr (onEdge D H p .lower)))) at c
    change x (lab (.inl (.inr (onEdge D H p .upper))))=y (lab (.inl (.inr (onEdge D H p .upper)))) at e
    change x (lab (.inr (.inr (.inr p))))=y (lab (.inr (.inr (.inr p)))) at d
    apply congrArg (fun v : ℝ => if 0<v then true else false)
    dsimp only [Pattern.value,Sum.elim_inr,SiteProjection.state,SiteProjection.pack,
      BlockLaw.bridgeValue,bridges]
    rw [a,c,e,d]

end MostLikelyDelaunay.Probability
