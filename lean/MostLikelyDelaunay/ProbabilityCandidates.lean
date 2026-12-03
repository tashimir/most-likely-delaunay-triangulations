-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.ProbabilityLayout
import MostLikelyDelaunay.ProbabilityLaw
import MostLikelyDelaunay.InputGraph
import MostLikelyDelaunay.SiteProjection

open MeasureTheory
open scoped InnerProductSpace
namespace MostLikelyDelaunay.Probability

open OrthogonalVisibility ConstantDecoding CandidateDecoding DyadicScales FieldGrid

def CertifiedEntry (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : Bars n m)
    (H : GridCellContactModel.Contacts D) (G : SimpleGraph (Fin n)) (j k i : ℕ) (β : ℝ) : Prop :=
  Certified μ G (cycle D (scale j)) (marked D H) (bridges D H (scale k))
    (field (dyadicStart (2*j+k)) i) β

theorem certificate (μ : Measure ℝ) [IsProbabilityMeasure μ] {a c β : ℝ} {M cap j k : ℕ}
    (P : CrossingPair μ a c cap j k) (list : Listed μ 2 β M cap j k)
    (D : Bars n m) (H : GridCellContactModel.Contacts D) {G : SimpleGraph (Fin n)}
    (inc : Incidence G D.low D.high) (v₀ : Fin n)
    (sites : Fintype.card (Sigma (Id D)) ≤ M) (edges : m≤M) :
    ∃ i, (j,k,i) ∈ CandidateList.indices cap ∧ CertifiedEntry μ D H G j k i β := by
  have ht : scale j ≤ 1/4 := (scale_antitone (show 2≤j by have := P.lower_index; omega)).trans (by norm_num [scale])
  exact list G _ _ _ v₀ _ (layout D H inc v₀ (scale_pos k) (scale_antitone P.order) ht) sites
    (by simpa using edges)

theorem certified_drawings (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (family : PolynomialFamily μ 2 γ) :
    ∃ (γ' c d : ℚ) (K A : ℕ), 0 < γ' ∧ (γ':ℝ) ≤ γ ∧ 0 < c ∧ 0 < d ∧ 3 ≤ K ∧ 0 < A ∧
      ∀ M : ℕ, 1≤M →
        let a := scale (K*Nat.clog 2 (M+1))
        let cap := TailScales.cutoff A γ' (c*a/2)
        (CandidateList.indices cap).card ≤ 13*(cap+1)^3 ∧
        (cap:ℝ) ≤ 4 + (2*(A:ℝ)/c)^(γ':ℝ)⁻¹ * (2*((M:ℝ)+1))^((K:ℝ)/γ') ∧
        ∃ j k, ∀ {n : ℕ} (es : List (Fin n × Fin n)) (D : Bars n es.length)
          (H : GridCellContactModel.Contacts D), RoutingInput.Represents D es.get →
          (PlaneEmbeddingForest.darts es).Nodup → RoutingInput.Cubic es.get → Fin n →
          Fintype.card (Sigma (Id D)) ≤ M → es.length ≤ M →
          ∃ i, (j,k,i) ∈ CandidateList.indices cap ∧
            CertifiedEntry μ D H (GridForest.graph es) j k i ((d:ℝ)*c*a^2/8) := by
  obtain ⟨γ',c,d,K,A,h,le,hc,hd,hK,hA,f⟩ := family
  refine ⟨γ',c,d,K,A,h,le,hc,hd,hK,hA,?_⟩
  intro M hM a cap
  obtain ⟨count,bound,j,k,P,list⟩ := f M hM
  refine ⟨count,bound,j,k,?_⟩
  intro n es D H rep simple cubic v₀ sites edges
  exact certificate μ P list D H (InputGraph.incidence es D rep simple cubic) v₀ sites edges

end MostLikelyDelaunay.Probability
