-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticPhysicalLaw
import MostLikelyDelaunay.Diffuse
import MostLikelyDelaunay.ExceptionalEvents

namespace MostLikelyDelaunay.EllipticPhysicalException
open MeasureTheory ProbabilityTheory OrthogonalVisibility Probability EllipticPhysicalLaw
open EllipticPhysical (physicalScore normalizedScore factor)
open scoped ENNReal

theorem small {I B : Type*} [Fintype I] [Fintype B] {D : Bars n m} (H : GridCellContactModel.Contacts D)
    (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (common : ∀ v : ℂ,‖v‖=1→ν.map (fun z=>inner ℝ v z)=μ)
    {G g : ℝ} (gpos : 0≤g) (dom : μ≤ENNReal.ofReal g • volume)
    (scaleBound : g*‖M.symm.toContinuousLinearMap‖≤G)
    (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→I) (each : ∀ b,Function.Injective (lab b))
    {τ : ℝ} (pos : 0≤τ) :
    (Measure.pi (fun _ : I=>ν.map M)).real {x | ∃ b q,|physicalScore H (t b) (u b) (field b) (x ∘ lab b) q|≤τ}
      ≤ 2*G*Fintype.card (Σ _ : B,Cells D)*τ := by
  let ρ:=Measure.pi (fun _ : I=>ν.map M)
  let κ:=‖M.symm.toContinuousLinearMap‖
  let xfer b := SiteProjection.state (lab b) (proj M D (t b) (u b))
  have kp : 0<κ := by
    by_contra! zero
    have z : M.symm.toContinuousLinearMap=0 := norm_eq_zero.mp (le_antisymm zero (norm_nonneg _))
    have no := DFunLike.congr_fun z (M 1)
    change M.symm (M 1)=0 at no
    simp at no
  have bound:=NearTie.transported ρ μ (fun _ : B => BlockLaw.sharedLaw (ι:=Sigma (Id D)) μ)
    gpos dom (mul_nonneg pos kp.le) (fun b=>blocks M H (t b) (field b))
    (fun b=>EllipticLayout.bridgeData M D H (u b)) xfer
    (fun b=>SiteProjection.state_law (ν.map M) μ _ (each b) _ (fun a=>projection M ν μ common (direction_unit ..)))
  have sub : {x | ∃ b q, |physicalScore H (t b) (u b) (field b) (x ∘ lab b) q|≤τ} ⊆
      {x | ∃ b q, |normalizedScore M H (t b) (u b) (field b) (x ∘ lab b) q|≤τ*κ} := by
    intro x hx
    obtain ⟨b,q,hit⟩:=hx
    let c:=actualCell D (t b) (u b) q
    have fp := EllipticPhysical.factor_pos M c 3
    have lb : κ⁻¹≤factor M c 3 := (EllipticProjection.scale_bounds M (EllipticGeometry.ray_unit c 3)).2.1
    have up : (factor M c 3)⁻¹≤κ := (inv_le_comm₀ fp kp).mpr lb
    refine ⟨b,q,?_⟩
    rw [EllipticPhysical.score_identity,abs_div,abs_of_pos fp,div_eq_mul_inv]
    exact mul_le_mul hit up (inv_nonneg.mpr fp.le) pos
  have ct : (∑ _ : B,Fintype.card (Cells D))=Fintype.card (Σ _ : B,Cells D) := by simp [Fintype.card_sigma]
  rw [ct] at bound
  apply ((measureReal_mono (μ:=ρ) sub).trans bound).trans
  calc 2*g*Fintype.card (Σ _ : B,Cells D)*(τ*κ)=2*(g*κ)*Fintype.card (Σ _ : B,Cells D)*τ := by ring
       _ ≤ _ := by gcongr

theorem exceptional {I B : Type*} [Fintype I] [Fintype B] {D : Bars n m} (H : GridCellContactModel.Contacts D)
    (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (common : ∀ v : ℂ,‖v‖=1→ν.map (fun z=>inner ℝ v z)=μ)
    {G g : ℝ} (gpos : 0≤g) (dom : μ≤ENNReal.ofReal g • volume)
    (scaleBound : g*‖M.symm.toContinuousLinearMap‖≤G) (strips : Strip.BoundedStrips (ν.map M) G)
    (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→I) (each : ∀ b,Function.Injective (lab b))
    {τ : ℝ} (pos : 0≤τ) (cent : I→IncirclePolynomial.Point) {σ : ℝ} (hs : σ≠0) :
    let bad:={x | ¬StabilityFaces.NoCollinear (fun i=>StabilityGeneric.point (cent i) σ (x i))}
    let tie:={x | ∃ b q,|physicalScore H (t b) (u b) (field b) (x ∘ lab b) q|≤τ}
    (Measure.pi (fun _ : I=>ν.map M)).real (tie∪bad) ≤ 2*G*Fintype.card (Σ _ : B,Cells D)*τ := by
  intro bad tie
  have gen:=Diffuse.no_collinear (ν.map M) strips cent hs
  rw [ae_iff] at gen
  rw [FaceTransfer.null_exception _ _ _ gen]
  exact small H M ν μ common gpos dom scaleBound t u field lab each pos

end MostLikelyDelaunay.EllipticPhysicalException
