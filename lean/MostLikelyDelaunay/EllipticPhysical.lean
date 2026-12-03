-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticLayout
import MostLikelyDelaunay.GeometryFieldSigns

namespace MostLikelyDelaunay.EllipticPhysical
open MeasureTheory ProbabilityTheory EllipticProjection EllipticTest EllipticGeometry
open EllipticLayout CellRealization OrthogonalVisibility Probability GeometryRays
open GeometryFieldTests BlockLaw SiteProjection Mode

noncomputable def factor (M : ℂ ≃L[ℝ] ℂ) (c : Cell) (i : Fin 4) := scale M.toContinuousLinearMap (ray c i)
noncomputable def markScale (M : ℂ ≃L[ℝ] ℂ) (t : ℚ) := factor M (mark t) 3

theorem factor_pos (M : ℂ ≃L[ℝ] ℂ) (c : Cell) (i : Fin 4) : 0<factor M c i :=
  (scale_bounds M (ray_unit c i)).1

theorem markScale_pos (M : ℂ ≃L[ℝ] ℂ) (t : ℚ) : 0<markScale M t := factor_pos ..

theorem marked {D : Bars n m} (M : ℂ ≃L[ℝ] ℂ) (H : GridCellContactModel.Contacts D)
    (t u : ℚ) (v : Fin n) :
    factor M (actualCell D t u (.inl ⟨v,Probability.marked D H v⟩)) 3 = markScale M t := by
  obtain ⟨sh,para,frm⟩:=marked_frame D H t u v
  exact frame_scale M sh para (Or.inl frm) 3

theorem slot_factor {D : Bars n m} (M : ℂ ≃L[ℝ] ℂ) (H : GridCellContactModel.Contacts D)
    (t u : ℚ) (a : Cells D) (i : Fin 4) :
    scale M.toContinuousLinearMap (directionAt D t u (slot H a i))=factor M (actualCell D t u a) i := by
  unfold factor
  rw [direction D H t u a i]
  split <;> simp [scale_neg]

theorem term {D : Bars n m} (M : ℂ ≃L[ℝ] ℂ) (H : GridCellContactModel.Contacts D)
    (t u : ℚ) (a : Cells D) (i : Fin 4) (z : ℂ) (v : ℝ) :
    let c := actualCell D t u a
    v*(factor M c i/factor M c 3)*normalized M (directionAt D t u (slot H a i)) z =
      (v*inner ℝ (directionAt D t u (slot H a i)) z)/factor M c 3 := by
  dsimp only
  rw [normalized,slot_factor]
  field_simp [(factor_pos M (actualCell D t u a) i).ne',(factor_pos M (actualCell D t u a) 3).ne']

theorem last {D : Bars n m} (M : ℂ ≃L[ℝ] ℂ) (H : GridCellContactModel.Contacts D)
    (t u : ℚ) (a : Cells D) (z : ℂ) :
    normalized M (directionAt D t u (slot H a 3)) z =
      inner ℝ (directionAt D t u (slot H a 3)) z/factor M (actualCell D t u a) 3 := by
  rw [normalized,slot_factor]

noncomputable def normalizedScore {D : Bars n m} (M : ℂ ≃L[ℝ] ℂ)
    (H : GridCellContactModel.Contacts D) (t u : ℚ) (field : ℝ) (y : Slots D→ℂ) (a : Cells D) :=
  Pattern.value (CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycleData M D t)
    (Probability.marked D H) (-field/markScale M t)))
    (bridgeData M D H u) (state id (fun p=>normalized M (directionAt D t u p)) y) a

noncomputable def physicalScore {D : Bars n m} (H : GridCellContactModel.Contacts D)
    (t u : ℚ) (field : ℝ) (y : Slots D→ℂ) (a : Cells D) :=
  Pattern.value (CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycle D t)
    (Probability.marked D H) (-field))) (bridges D H u)
    (state id (fun p z=>inner ℝ (directionAt D t u p) z) y) a

theorem score_identity {D : Bars n m} (M : ℂ ≃L[ℝ] ℂ) (H : GridCellContactModel.Contacts D)
    (t u : ℚ) (lam : ℝ) (y : Slots D→ℂ) (a : Cells D) :
    normalizedScore M H t u lam y a = physicalScore H t u lam y a/factor M (actualCell D t u a) 3 := by
  let c:=actualCell D t u a
  let d (i : Fin 4) := directionAt D t u (slot H a i)
  let w₀ := DecisionCell.wa (GeometryArea.kind c.shape) (c.t:ℝ)
  let w₁ := DecisionCell.wb (c.t:ℝ)
  let w₂ := DecisionCell.wc (GeometryArea.kind c.shape) (c.t:ℝ)
  let raw (i : Fin 4) := inner ℝ (d i) (y (slot H a i))
  let normed (i : Fin 4) := normalized M (d i) (y (slot H a i))
  let S := factor M c 3
  let adjust (w : ℝ) (i : Fin 4) := w*(factor M c i/S)
  have product (w : ℝ) (i : Fin 4) : adjust w i * normed i=(w*raw i)/S := term M H t u a i _ w
  have finalTerm : normed 3=raw 3/S := last M H t u a _
  cases a with
  | inl q =>
    let f := if q.2=Probability.marked D H q.1 then -lam else 0
    let g := if q.2=Probability.marked D H q.1 then -lam/markScale M t else 0
    have fld : g=f/S := by
      by_cases eqn : q.2=Probability.marked D H q.1
      · have pair : q=⟨q.1,Probability.marked D H q.1⟩ := by cases q;congr
        have hit : S=markScale M t := by
          change factor M (actualCell D t u (.inl q)) 3=_
          conv_lhs => rw [pair]
          exact marked M H t u _
        simp [f,g,eqn,hit]
      · simp [f,g,eqn]
    have sh := shape_eq D q.2 t
    have wzero : w₀=DecisionCell.wa (kind (window D q.2)) t := congrArg (fun v=>DecisionCell.wa v t) sh
    have wtwo : w₂=DecisionCell.wc (kind (window D q.2)) t := congrArg (fun v=>DecisionCell.wc v t) sh
    change adjust w₀ 0*normed 0+adjust w₁ 1*normed 1+adjust w₂ 2*normed 2+g-normed 3=
      (DecisionCell.wa (kind (window D q.2)) t*raw 0+w₁*raw 1+DecisionCell.wc (kind (window D q.2)) t*raw 2+f-raw 3)/S
    rw [product,product,product,finalTerm,fld,wzero,wtwo]
    ring
  | inr e =>
    change adjust w₀ 0*normed 0+adjust w₁ 1*normed 1-adjust w₂ 2*normed 2-normed 3=
      (w₀*raw 0+w₁*raw 1-w₂*raw 2-raw 3)/S
    rw [product,product,product,finalTerm]
    ring

theorem same_sign {D : Bars n m} (M : ℂ ≃L[ℝ] ℂ) (H : GridCellContactModel.Contacts D)
    (t u : ℚ) (lam : ℝ) (y : Slots D→ℂ) (a : Cells D) :
    0 < normalizedScore M H t u lam y a ↔ 0 < physicalScore H t u lam y a := by
  rw [score_identity,div_pos_iff_of_pos_right (factor_pos ..)]

end MostLikelyDelaunay.EllipticPhysical
