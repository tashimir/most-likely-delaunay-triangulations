-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.CandidateScales

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.CandidateList

open CandidateScales DyadicScales FieldGrid FieldResponse CellTests Truncation

def indices (cap : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range (cap+1)).product ((Finset.range (cap+1)).product (Finset.range (12*cap+1))))).filter
    fun q => 3 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.2 ≤ 4*(2*q.1+q.2.1) ∧
      (q.2.2 = 0 ∨ field (dyadicStart (2*q.1+q.2.1)) (q.2.2-1) < 1/4)

theorem count (cap : ℕ) : (indices cap).card ≤ 13*(cap+1)^3 := by
  calc
    _ ≤ _ := Finset.card_filter_le ..
    _ = (cap+1)*((cap+1)*(12*cap+1)) := by simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
    _ ≤ _ := by ring_nf; omega

theorem contains {cap j k i : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k) (hk : k ≤ cap)
    (hi : i ≤ 4*(2*j+k)) (hp : ∀ n < i, field (dyadicStart (2*j+k)) n < 1/4) :
    (j,k,i) ∈ indices cap := by
  simp only [indices, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega,by omega,by omega⟩,hj,hjk,hi,by
    by_cases hz : i = 0
    · exact Or.inl hz
    · exact Or.inr (hp (i-1) (by omega))⟩

theorem calibrated_entry (μ : Measure ℝ) [IsProbabilityMeasure μ] {C₀ J G a c cν : ℝ}
    {cap j k : ℕ} (ha : 0 < a) (hc : 0 < c) (hJ : 0 < J) (hJG : J ≤ G) (hν : cν ≤ J/2)
    (hcmax : c ≤ cν*J/(250*G*(max 1 (C₀*G))^2)) (P : CrossingPair μ a c cap j k)
    (fields : HasField μ C₀ J G j k) (v : Coefficients) (R : InRange v C₀ (scale j) (scale k))
    {ι : Type} [Fintype ι] (g : LinearCycle ι) (d : ι) (hne : g.predecessor d ≠ d)
    (hga : |g.a d-1| ≤ C₀*scale j) (hgb : |g.b d| ≤ C₀*scale j) (hgc : |g.c d| ≤ C₀*scale j) :
    ∃ i, (j,k,i) ∈ indices cap ∧
      let θ : ℝ := field (dyadicStart (2*j+k)) i
      7/5*interaction μ v ≤ bias μ g d θ ∧ bias μ g d θ < 21/10*interaction μ v ∧
      |θ| ≤ (6*(max 1 (C₀*G))^2/J)*joint μ (scale j) (scale k) ∧ |θ| < mean μ (scale j) := by
  obtain ⟨i,hi,_,_,lo,up,size,prior⟩ := fields v R g d hne hga hgb hgc
  have hθ : (0:ℝ) ≤ field (dyadicStart (2*j+k)) i := by unfold field dyadicStart; positivity
  refine ⟨i,contains P.lower_index P.order P.cap hi prior,?_⟩
  dsimp only
  rw [abs_of_nonneg hθ]
  exact ⟨lo,up,size,field_below_cycle hJ hJG hν (lt_max_of_lt_left zero_lt_one)
    ((by positivity : 0 < a/2).trans P.cycle_lower) size (separation μ hc P).le hcmax⟩

end MostLikelyDelaunay.CandidateList
