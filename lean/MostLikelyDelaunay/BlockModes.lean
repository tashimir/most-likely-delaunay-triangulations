-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.LinearDecoding
import MostLikelyDelaunay.NonconstantBlock

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BlockModes

open BlockLaw Pattern CellTests CycleMarginals ConstantDecoding BridgeWeights BridgeExpansion
open NonconstantBlock

variable {V E : Type*} {C : V → Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]

noncomputable def mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : (v : V) → LinearCycle (C v)) (h : Bridges (Sigma C) E) (s : Sigma C ⊕ E → Bool) : ℝ :=
  ((sharedLaw μ).prod (privateLaw μ)).real (readout (flatten g) h ⁻¹' {s})

omit [Fintype V] [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)] [DecidableEq V] in
private theorem endpoint_abs (e : E → Sigma C) (s : Sigma C ⊕ E → Bool) :
    |endpoints e s| ≤ Fintype.card E := by
  unfold endpoints
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : E, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      cases hu : s (.inr i) <;> cases hv : s (.inl (e i)) <;> norm_num [hu,hv,signOf]
    _ = _ := by simp

theorem gap (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (G : SimpleGraph V) (g : (v : V) → LinearCycle (C v)) (d : (v : V) → C v)
    (θ : ℝ) (h : Bridges (Sigma C) E)
    (I : Incidence G (fun e => (h.left e).1) (fun e => (h.right e).1))
    {a b c ax bx cx C₀ D G₀ t t' cν : ℝ} (hc : 0 ≤ cν)
    (H : Homogeneous (flatten (fieldCycles g d θ)) h a b c ax bx cx)
    (P : FixedBridges.Parameters μ (flatten (fieldCycles g d θ)) h C₀ D G₀ t t')
    (m : ℕ) (hm : Fintype.card (Sigma C) ≤ m) (hn : Fintype.card E ≤ m)
    (ht : t' ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1)
    (hcycle : ∀ v, CycleRepair.OneCycle (g v).predecessor)
    (hinj : ∀ v, Function.Injective (g v).predecessor)
    (hfix : ∀ v q, (g v).predecessor q ≠ q)
    {M baseline R δ : ℝ} (hδ : 0 < δ) :
    let A := Truncation.mean μ t
    let B := weight μ a b c ax (-cx) bx
    let K := weight μ a b c ax bx cx
    let T := BridgeRemainder.constant D*(m:ℝ)^2*A*Truncation.joint μ t t'
    let X := fun v => 12*D*Fintype.card (C v)*A
    let F := fieldCycles g d θ
    0 < B → 0 < K → 7/5*min B K ≤ M → M ≤ 13/5*min B K →
    (∀ v q, cν/2*A ≤ CycleCoefficient.kappa μ ((g v).a ((g v).predecessor q))
      ((g v).a q) ((g v).b q) ((g v).c q)) →
    (∀ v, Real.exp (X v) ≤ 3/2) →
    (∀ s : Sigma C ⊕ E → Bool, ∀ U : Finset V,
      |(∏ v ∈ U, FieldLaw.normalized μ (F v) (fun q => s (.inl ⟨v,q⟩)))-1| ≤ 1/8) →
    (∀ S : Finset V, |(∏ v,FieldLaw.normalized μ (F v) (fun _ => phase S v)) -
        (baseline-2*M*S.card)| ≤ R) →
    6*max B K+27/4*G₀*|θ| ≤ cν*A/2 →
    (∀ v, 9/4*((X v)^2*Real.exp (X v))+2*T ≤ cν*A/4) →
    2*δ ≤ cν*A → 2*δ ≤ 4*min B K/5-2*(R+T) →
    (Fintype.card E : ℝ)*(B+K)+T ≤ 7/8 →
    ∀ smax, (∀ r, mass μ F h r ≤ mass μ F h smax) →
      LinearDecoding.correct G d smax ∧ ∀ s, ¬ LinearDecoding.correct G d s →
        mass μ F h s ≤ mass μ F h smax - 2*δ/2^Fintype.card (Sigma C ⊕ E) ∧
        mass μ F h s ≤ (1-δ)*mass μ F h smax := by
  intro A B K T X F hB hK hlow hhigh hκ hexp hsup hprod hcost hrem mixedGap constGap hcap mode hmode
  let _ : DecidableEq E := Classical.decEq E
  have hp (e : E) (q : Sigma C) (_ : q = h.left e ∨ q = h.right e) :
      q ≠ (flatten F).predecessor q := by
    intro eq
    apply hfix q.1 q.2
    have heq : (⟨q.1,(g q.1).predecessor q.2⟩ : Sigma C) = q := eq.symm
    exact eq_of_heq (Sigma.mk.inj heq).2
  let p := NonconstantBlock.probability μ F h
  have cap (s : Sigma C ⊕ E → Bool) : p s ≤ 2 := by
    have bnd := normalized_block_bound μ F h s H P hp m hm hn ht hsize
    change |p s - ((∏ v, FieldLaw.normalized μ (F v) (fun q => s (.inl ⟨v,q⟩))) +
        B*endpoints h.left s - K*endpoints h.right s)| ≤ T at bnd
    have hleft := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (endpoint_abs h.left s)) hB.le
    have hright := mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (endpoint_abs h.right s)) hK.le
    have hpro := (abs_le.mp (hsup s Finset.univ)).2
    have hsum := (abs_le.mp bnd).2
    linarith only [hpro,hsum,hleft,hright,hcap]
  have improve : ∀ s, ¬ LinearDecoding.correct G d s → ∃ u, p s + 2*δ ≤ p u := by
    apply LinearDecoding.improvements G d p
    · intro s v ht' hf'
      let z := false
      have hmixed := linear_gain μ g d θ h v s z hc H P hp m hm hn ht hsize
        (hcycle v) (hinj v) (hfix v) ht' hf' (hκ v) (I.cubic v).le
        hB.le hK.le (hexp v) (hsup s (Finset.univ.erase v)) hcost (hrem v)
      change cν*A ≤ p (repair v z s)-p s at hmixed
      exact ⟨repair v z s,by linarith only [mixedGap,hmixed]⟩
    · intro U S hU hS x
      let y := optimal (fun e => (h.left e).1) (fun e => (h.right e).1) B K U
      have constant := ConstantBlock.gap μ G F h I H P hp m hm hn ht hsize (B := B) (K := K)
        rfl rfl hB hK hlow hhigh hprod hS hU x
      change p (ConstantBlock.choice S x) + (4*min B K/5 - 2*(R+T)) ≤ p (ConstantBlock.choice U y) at constant
      exact ⟨y,by linarith only [constGap,constant]⟩
  exact LinearDecoding.margins (mass μ F h) _ _ hδ cap improve mode hmode

end MostLikelyDelaunay.BlockModes
