-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryFields
set_option maxHeartbeats 1600000

namespace MostLikelyDelaunay.GeometryFieldTests

open OrthogonalVisibility Probability GeometryLabels GeometryRays GeometryFields
open CellRealization GeometryArea GeometryLinear IncirclePolynomial
open scoped InnerProductSpace

theorem shape_eq (D : Bars n m) (q : Id D v) (t : ℚ) :
    GeometryArea.kind (CycleRecords.cycleRecord t (window D q)).shape = Probability.kind (window D q) := by
  unfold CycleRecords.cycleRecord cycleCell Probability.kind
  cases CycleRecords.direction (window D q).1.2 (window D q).1.1 <;>
    cases CycleRecords.direction (window D q).1.2 (window D q).2 <;> rfl

theorem scalar {D : Bars n m} (H : GridCellContactModel.Contacts D) (t u field : ℚ) (r : ℕ) (b : Fin k)
    (x : Slots D→ℂ) (a : Cells D) :
    let c:=GeometryAssembly.moveCell r b (actualCell D t u a)
    let v (i : Fin 4) := vel (x (slot H a i)) (complexOf (offset H t u field (slot H a i)))
    GeometryLinear.linear c v =
      Pattern.value (CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycle D (t:ℝ)) (marked D H) (-(field:ℝ))))
        (bridges D H u) (SiteProjection.state id (fun p z => inner ℝ (directionAt D t u p) z) x) a := by
  intro c v
  dsimp only [GeometryLinear.linear]
  rw [projected H t u field a 0,projected H t u field a 1,projected H t u field a 2,projected H t u field a 3]
  cases a with
  | inl q =>
    have sh : GeometryArea.kind (GeometryAssembly.moveCell r b (actualCell D t u (.inl q))).shape=Probability.kind (window D q.2) :=
      shape_eq D q.2 t
    change DecisionReadout.value _ _ _ _ _ _=_
    dsimp only [c] at *
    rw [sh]
    have tt : (GeometryAssembly.moveCell r b (actualCell D t u (.inl q))).t=t := rfl
    rw [tt]
    by_cases mark : q.2=marked D H q.1 <;>
    simp [GeometryRays.reversed,slot,amount,Pattern.value,SiteProjection.state,SiteProjection.pack,CycleMarginals.flatten,
      NonconstantBlock.fieldCycles,FieldResponse.withField,cycle,BlockLaw.level,DecisionReadout.value,mark]
    all_goals ring
  | inr e =>
    dsimp only [c] at *
    simp [GeometryRays.reversed,slot,amount,Pattern.value,SiteProjection.state,SiteProjection.pack,bridges,
      BlockLaw.bridgeValue,DecisionReadout.value,GeometryAssembly.moveCell,actualCell,bridgeCell,GeometryArea.kind]
    ring

theorem design_identity (base off jit : GridCurves.Point) (σ : ℚ) (z : ℂ) :
    let cent : GridCurves.Point := base+σ • off+jit
    ((cent.1+(σ:ℝ)*z.re,cent.2+(σ:ℝ)*z.im) : Point) =
    GridCurves.realPoint base+DecisionPerturbation.move (σ:ℝ) (vel z (complexOf off)) (GridCurves.realPoint jit) := by
  dsimp only
  apply Prod.ext <;> simp [vel,complexOf,GridCurves.realPoint,DecisionPerturbation.move,smul_eq_mul] <;> ring

end MostLikelyDelaunay.GeometryFieldTests
