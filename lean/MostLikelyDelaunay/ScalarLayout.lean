-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.CandidateScales
import MostLikelyDelaunay.NonconstantBlock
import MostLikelyDelaunay.ConstantDecoding

open MeasureTheory

namespace MostLikelyDelaunay.ScalarLayout

open BlockLaw CellTests CandidateScales CycleMarginals NonconstantBlock

variable {V E : Type*} {C : V → Type*} [DecidableEq V] [Fintype E]

structure Layout (G : SimpleGraph V) (g : (v : V) → LinearCycle (C v))
    (d : (v : V) → C v) (h : Bridges (Sigma C) E) (v₀ : V) (k : Coefficients)
    (C₀ t t' : ℝ) : Prop where
  graph : ConstantDecoding.Incidence G (fun e => (h.left e).1) (fun e => (h.right e).1)
  cycle : ∀ v, CycleRepair.OneCycle (g v).predecessor
  inj : ∀ v, Function.Injective (g v).predecessor
  noFix : ∀ v q, (g v).predecessor q ≠ q
  range : InRange k C₀ t t'
  a_range : ∀ v q, |(g v).a q-1| ≤ C₀*t
  b_lower : ∀ v q, t/C₀ ≤ (g v).b q
  b_upper : ∀ v q, (g v).b q ≤ C₀*t
  c_range : ∀ v q, |(g v).c q| ≤ C₀*t
  common : BridgeExpansion.Homogeneous (flatten g) h k.ca k.cb k.cc k.ba k.bb k.bc
  incidence : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y
  free : ∀ e, (h.left e).2 ≠ d (h.left e).1 ∧ (h.right e).2 ≠ d (h.right e).1
  designated : ∀ v, (g v).a (d v) = (g v₀).a (d v₀) ∧ (g v).b (d v) = (g v₀).b (d v₀) ∧
    (g v).c (d v) = (g v₀).c (d v₀)

variable {G : SimpleGraph V} {g : (v : V) → LinearCycle (C v)} {d : (v : V) → C v}
variable {h : Bridges (Sigma C) E} {v₀ : V} {k : Coefficients} {C₀ t t' : ℝ}

theorem Layout.bias_eq [∀ v, Fintype (C v)] (L : Layout G g d h v₀ k C₀ t t')
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (lam : ℝ) (v : V) :
    FieldResponse.bias μ (g v) (d v) lam = FieldResponse.bias μ (g v₀) (d v₀) lam :=
  FieldCandidates.bias_eq_of_coefficients μ (g v) (g v₀) (d v) (d v₀)
    (L.noFix v (d v)) (L.noFix v₀ (d v₀))
    (L.designated v).1 (L.designated v).2.1 (L.designated v).2.2 lam

theorem Layout.homogeneous [∀ v, DecidableEq (C v)] (L : Layout G g d h v₀ k C₀ t t') (lam : ℝ) :
    BridgeExpansion.Homogeneous (flatten (fieldCycles g d (-lam))) h k.ca k.cb k.cc k.ba k.bb k.bc :=
  ⟨L.common.corner, L.common.bridge⟩

theorem Layout.parameters [Fintype V] [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]
    (L : Layout G g d h v₀ k C₀ t t') (μ : Measure ℝ) [IsProbabilityMeasure μ] (lam : ℝ)
    {D G₀ : ℝ} (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hLip : ∀ x y, |LocalMeans.cdf μ x-LocalMeans.cdf μ y| ≤ G₀*|x-y|)
    (hD : 1 ≤ D) (hG : 0 ≤ G₀) (hGD : G₀ ≤ D) (hGC : G₀*C₀ ≤ D)
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hC₀ : 0 < C₀)
    (hlam : |lam| ≤ Truncation.mean μ t) (hsmall : 4*D*Truncation.mean μ t ≤ 1) :
    FixedBridges.Parameters μ (flatten (fieldCycles g d (-lam))) h C₀ D G₀ t t' := by
  have ab (v : V) (q : C v) : |(g v).b q| ≤ C₀*t := by
    rw [abs_of_nonneg ((div_nonneg ht hC₀.le).trans (L.b_lower v q))]
    exact L.b_upper v q
  refine ⟨hsym, ?_, ?_, L.incidence, hLip, hG, hGD, ht, ht', hD, hGC,
    fun i => ⟨ab i.1 i.2, L.c_range ..⟩, ?_, ?_, ?_, hsmall⟩
  · rintro ⟨u,i⟩ ⟨v,j⟩ eq
    have huv := congrArg Sigma.fst eq
    change u = v at huv
    subst v
    have heq : (⟨u,(g u).predecessor i⟩ : Sigma C) = ⟨u,(g u).predecessor j⟩ := eq
    rw [(L.inj u) (eq_of_heq (Sigma.mk.inj heq).2)]
  · intro e eq
    exact (L.graph.adjacent e).ne (congrArg Sigma.fst eq)
  · intro e
    obtain ⟨ha,hb,hc⟩ := L.common.bridge e
    rw [hb,hc,abs_of_nonneg ((div_nonneg ht' hC₀.le).trans L.range.bridge_b_lo),
      abs_of_nonneg ((div_nonneg ht' hC₀.le).trans L.range.bridge_c_lo)]
    exact ⟨L.range.bridge_b_hi,L.range.bridge_c_hi⟩
  · intro e
    simp [flatten,fieldCycles,FieldResponse.withField,(L.free e).1,(L.free e).2]
  · intro i
    by_cases hd : i.2 = d i.1
    · simpa [flatten,fieldCycles,FieldResponse.withField,hd] using hlam
    · simpa [flatten,fieldCycles,FieldResponse.withField,hd] using Truncation.mean_nonneg μ ht

end MostLikelyDelaunay.ScalarLayout
