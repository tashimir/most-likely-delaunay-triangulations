-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityObserve
import MostLikelyDelaunay.StabilityGeneric
import MostLikelyDelaunay.GeometricPrecision
import MostLikelyDelaunay.NearTie
import MostLikelyDelaunay.FaceTransfer

namespace MostLikelyDelaunay.ExceptionalEvents
open MeasureTheory OrthogonalVisibility Probability SiteProjection BlockLaw
open scoped InnerProductSpace ENNReal

theorem density_bound (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    (projection : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (cap : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z => ENNReal.ofReal (f z))) :
    ∃ G : ℕ, 0<G ∧ μ≤ENNReal.ofReal (G:ℝ) • volume := by
  let φ:=fun r:ℝ => f (r:ℂ)
  have mφ : Measurable φ := hm.comp Complex.continuous_ofReal.measurable
  have eq : ν=RadialProjection.law (fun r => ENNReal.ofReal (φ r)) := by
    rw [density,RadialProjection.law];congr 1;funext z
    rw [show φ ‖z‖=f z by apply radial;simp]
  let : IsProbabilityMeasure (RadialProjection.law (fun r => ENNReal.ofReal (φ r))) := eq ▸ inferInstance
  obtain ⟨g,G,_,bds,_,_,_,laws⟩:=RadialProjection.scalar_density mφ (fun r=>pos _) (fun r=>cap _)
  have sc : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    rw [←(projection 1 (by simp)).map_eq,eq]; exact laws 1 (by simp)
  refine ⟨⌈G⌉₊+1,by omega,DensityNormalization.domination μ g sc (fun x=>?_ )⟩
  push_cast; linarith only [(bds x).2,Nat.le_ceil G]

theorem budgets {I B : Type*} [Fintype I] [Fintype B] {D : Bars n m} (H : GridCellContactModel.Contacts D)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    {G : ℕ} (gpos : 0<G) (dom : μ≤ENNReal.ofReal (G:ℝ) • volume)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (t u : B→ℚ) (field : B→ℝ) (lab : B→Slots D→I) (each : ∀ b,Function.Injective (lab b))
    (hI : 0<Fintype.card I) (hM : 0<Fintype.card (Σ _ : B,Cells D)) {β : ℚ} (hb : 0<β) :
    let M:=Fintype.card (Σ _ : B,Cells D)
    let tau : ℚ:=β/(16*G*M*2^M)
    let g b:=CycleMarginals.flatten (NonconstantBlock.fieldCycles (cycle D (t b)) (marked D H) (-(field b)))
    let h b:=bridges D H (u b)
    let stateAt b:=state (lab b) (fun a z => inner ℝ (directionAt D (t b) (u b) a) z)
    let tie : Set (I→ℂ):={x|∃ b j, |Pattern.value (g b) (h b) (stateAt b x) j|≤(tau:ℝ)}
    0<tau ∧ ∃ s : ℕ, 1≤s ∧ 256*(Fintype.card I:ℝ)*ν.real {x| (2:ℝ)^s<‖x‖}≤β ∧
    ∀ (cent : I→IncirclePolynomial.Point) {σ : ℝ},σ≠0 →
      let bad : Set (I→ℂ) := {x | ¬StabilityFaces.NoCollinear (fun i=>StabilityGeneric.point (cent i) σ (x i))}
      (Measure.pi (fun _ : I=>ν)).real (tie∪bad)≤(β:ℝ)/(8*2^M) := by
  intro M tau g h stateAt tie
  have hr : (0:ℝ)<β := by exact_mod_cast hb
  have hg : (0:ℝ)<G := by exact_mod_cast gpos
  have hm' : 0<M := hM
  have ht : 0<tau := by dsimp [tau]; positivity
  have val : (tau:ℝ)=GeometricPrecision.tolerance (β:ℝ) G M := by
    simp [tau,GeometricPrecision.tolerance]
  obtain ⟨C,_,γ,hγ,htail⟩:=tail
  have rad:=GeometricPrecision.confinement ν norm (show 0≤(C:ℝ) by positivity)
    (show 0<(γ:ℝ) by exact_mod_cast hγ) hr _ hI (fun j hj=>htail j hj)
  refine ⟨ht,_,rad.1,rad.2.1,fun cent σ hs=>?_⟩
  let ρ:=Measure.pi (fun _ : I=>ν)
  have gen:=StabilityGeneric.no_collinear ν ac cent hs
  rw [ae_iff] at gen
  dsimp only
  rw [FaceTransfer.null_exception _ _ _ gen]
  have upper:=NearTie.transported ρ μ (fun _ : B => sharedLaw (ι:=Sigma (Id D)) μ) hg.le dom
    (show 0≤(tau:ℝ) by exact_mod_cast ht.le) g h stateAt
    (fun b => state_law ν μ _ (each b) _ (fun a => law _ (direction_unit D (t b) (u b) a)))
  have counts : (∑ _b : B,Fintype.card (Cells D))=M := by simp [M,Fintype.card_sigma]
  have bound : 2*(G:ℝ)*M*(tau:ℝ)=(β:ℝ)/(8*2^M) := by
    rw [val];exact (GeometricPrecision.tolerance_budget M hm' hg hr.le (P:=1/(2:ℝ)^M) le_rfl).1
  exact upper.trans (by rw [counts,bound])

end MostLikelyDelaunay.ExceptionalEvents
