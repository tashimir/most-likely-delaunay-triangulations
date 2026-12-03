-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticCertificates
import MostLikelyDelaunay.Suitable

namespace MostLikelyDelaunay.EllipticBlocks
open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate
open OrthogonalVisibility Probability MeasureTheory Suitable EllipticLayout
open EllipticProjection EllipticGeometry GeometryRays EllipticRanges

noncomputable def fourthScale (M : ℂ ≃L[ℝ] ℂ) (t : ℚ) : ℝ :=
  EllipticProjection.scale M.toContinuousLinearMap (ray (mark t) 3)

def BlockCert (M : ℂ ≃L[ℝ] ℂ) {raw : List Arc} {cap : ℕ} (A : Template raw)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : Block cap) (β : ℚ) : Prop :=
  CandidateDecoding.Certified μ (GridForest.graph (encoded raw)) (cycleData M A.D (t b)) (marked A.D A.contacts)
    (bridgeData M A.D A.contacts (u b)) ((field b:ℝ)/fourthScale M (t b)) β

theorem constants (M : ℂ ≃L[ℝ] ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (family : EllipticCertificates.PolynomialFamily ‖M.symm.toContinuousLinearMap‖⁻¹
      ‖M.toContinuousLinearMap‖ μ (6*condition M) γ) :
    ∃ (γ' c d : ℚ) (K a : ℕ), 0<γ' ∧ 0<c ∧ 0<d ∧
      ∀ raw : List Arc,∀ A : Template raw, Degree raw → Simple raw → Fin (names raw).length →
      let m:=budget raw
      let cap:=limit γ' c K a m
      let β:=threshold c d K m
      0<β ∧ β≤1/2 ∧ ∃ b : Block cap, BlockCert M A μ b β := by
  obtain ⟨γ',c,d,K,a,hγ,_,hc,hd,_,_,all⟩:=family
  refine ⟨γ',c,d,K,a,hγ,hc,hd,?_⟩
  intro raw A deg simple v m cap β
  have size : Fintype.card (Sigma (Id A.D))+(encoded raw).length≤96643*((names raw).length+1)^3 :=
    (cell_count A.D).le.trans A.size
  have one : 1≤m := by dsimp [m,budget];omega
  obtain ⟨_,_,j,k,P,list⟩:=all m one
  let t₀:=Enumerated.scale j
  let u₀:=Enumerated.scale k
  have sp (p : ℕ) : 0<Enumerated.scale p := by dsimp [Enumerated.scale];positivity
  have ht : t₀<1/4 := by
    have h:=DyadicScales.scale_antitone P.lower_index
    change DyadicScales.scale j ≤ DyadicScales.scale 3 at h
    have small : DyadicScales.scale j < (1/4:ℚ) := h.trans_lt (by norm_num [DyadicScales.scale])
    rwa [←cast_scale,Rat.cast_lt] at small
  have ut : u₀≤t₀ := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [t₀,u₀,cast_scale] using DyadicScales.scale_antitone P.order
  have inc:=InputGraph.incidence (encoded raw) A.D A.rep (input_simple _ simple)
    ((GridSparseLabels.cubic_iff _).2 (input_degree _ deg))
  have L:=EllipticLayout.layout M A.D A.contacts inc v (sp k) ut ht
  simp only [t₀,cast_scale] at L
  have ss:=scale_bounds M (ray_unit (mark t₀) 3)
  obtain ⟨i,mem,good⟩:=list (fourthScale M t₀) ss.2.1 ss.2.2 (GridForest.graph (encoded raw))
    (cycleData M A.D t₀) (marked A.D A.contacts) (bridgeData M A.D A.contacts u₀) v (coeffs M t₀ u₀) L
    (by dsimp [m,budget];omega) (by simpa using (show (encoded raw).length≤m by dsimp [m,budget];omega))
  obtain ⟨b,lt,hit⟩:=List.mem_iff_getElem.mp ((listed cap _).2 mem)
  let z : Block cap:=⟨b,lt⟩
  have index : (table cap).get z=(j,k,i) := hit
  have dy := sp (K*Nat.clog 2 (m+1))
  have pos : 0<β := by apply lt_min <;> positivity
  refine ⟨pos,min_le_right ..,z,?_⟩
  unfold BlockCert t u field CandidateTemplate.j CandidateTemplate.k num
  rw [index]
  apply CandidateDecoding.weaken _ _ _ _ _ _ good
  have le : β≤d*c*(Enumerated.scale (K*Nat.clog 2 (m+1)))^2/8 := min_le_left ..
  rw [←cast_scale]
  exact_mod_cast le

end MostLikelyDelaunay.EllipticBlocks
