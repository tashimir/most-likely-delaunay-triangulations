-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.CycleRepair
import MostLikelyDelaunay.PhaseProduct
import MostLikelyDelaunay.BridgeExpansion

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.NonconstantBlock

open BlockLaw Pattern CellTests FieldLaw CycleMarginals BridgeWeights

variable {V E : Type*} {C : V → Type*} [DecidableEq V]

def repair (v : V) (z : Bool) (s : Sigma C ⊕ E → Bool) : Sigma C ⊕ E → Bool
  | .inl q => if q.1 = v then z else s (.inl q)
  | .inr e => s (.inr e)

def endpoints [Fintype E] (l : E → Sigma C) (s : Sigma C ⊕ E → Bool) : ℝ :=
  ∑ x, signOf (s (.inr x)) * signOf (s (.inl (l x)))

def interaction [Fintype E] (l r : E → Sigma C) (B D : ℝ) (s : Sigma C ⊕ E → Bool) : ℝ :=
  B*endpoints l s - D*endpoints r s

private theorem endpoint_change [Fintype E] (l : E → Sigma C)
    (v : V) (z : Bool) (s : Sigma C ⊕ E → Bool) :
    |endpoints l (repair v z s) - endpoints l s| ≤
      2*((Finset.univ.filter fun e => (l e).1 = v).card:ℝ) := by
  classical
  unfold endpoints
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ e : E, (if (l e).1 = v then (2:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : (l e).1 = v
      · cases hz : z <;> cases h1 : s (.inr e) <;> cases h2 : s (.inl (l e)) <;>
          norm_num [repair,h,h1,h2,signOf]
      · simp [repair,h]
    _ = _ := by
      rw [← Finset.sum_filter (fun e => (l e).1 = v) (fun _ => (2:ℝ))]
      simp [mul_comm]

theorem bridge_loss [Fintype E] (l r : E → Sigma C) (v : V) (z : Bool)
    (s : Sigma C ⊕ E → Bool) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (degree : (Finset.univ.filter fun e => (l e).1 = v).card +
      (Finset.univ.filter fun e => (r e).1 = v).card ≤ 3) :
    |interaction l r B D (repair v z s) - interaction l r B D s| ≤ 6*max B D := by
  let L := (Finset.univ.filter fun e => (l e).1 = v).card
  let R := (Finset.univ.filter fun e => (r e).1 = v).card
  have hc : (L:ℝ)+(R:ℝ) ≤ 3 := by exact_mod_cast degree
  let s' := repair v z s
  have left := endpoint_change l v z s
  have right := endpoint_change r v z s
  change |endpoints l s' - endpoints l s| ≤ 2*(L:ℝ) at left
  change |endpoints r s' - endpoints r s| ≤ 2*(R:ℝ) at right
  change |interaction l r B D s' - interaction l r B D s| ≤ _
  unfold interaction
  rw [show B*endpoints l s'-D*endpoints r s'-(B*endpoints l s-D*endpoints r s) =
      B*(endpoints l s'-endpoints l s)-D*(endpoints r s'-endpoints r s) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg hD]
  have hBL := mul_le_mul (le_max_left B D) left (abs_nonneg _) (hB.trans (le_max_left ..))
  have hDR := mul_le_mul (le_max_right B D) right (abs_nonneg _) (hD.trans (le_max_right ..))
  nlinarith only [hBL,hDR,mul_le_mul_of_nonneg_left hc (hB.trans (le_max_left B D))]

theorem product_change [Fintype V] (f : (v : V) → (C v → Bool) → ℝ)
    (v : V) (z : Bool) (s : Sigma C ⊕ E → Bool) :
    (∏ i, f i (fun q => repair v z s (.inl ⟨i,q⟩))) - (∏ i, f i (fun q => s (.inl ⟨i,q⟩))) =
      (f v (fun _ => z)-f v (fun q => s (.inl ⟨v,q⟩))) *
        ∏ i ∈ Finset.univ.erase v, f i (fun q => s (.inl ⟨i,q⟩)) := by
  have rest : (∏ i ∈ Finset.univ.erase v, f i (fun q => repair v z s (.inl ⟨i,q⟩))) =
      ∏ i ∈ Finset.univ.erase v, f i (fun q => s (.inl ⟨i,q⟩)) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [repair, (Finset.mem_erase.mp hi).1]
  rw [← Finset.prod_erase_mul Finset.univ (fun i => f i (fun q => repair v z s (.inl ⟨i,q⟩))) (Finset.mem_univ v),
    ← Finset.prod_erase_mul Finset.univ (fun i => f i (fun q => s (.inl ⟨i,q⟩))) (Finset.mem_univ v), rest]
  simp [repair]
  ring

theorem gain [Fintype V] [Fintype E] (f : (v : V) → (C v → Bool) → ℝ)
    (l r : E → Sigma C) (v : V) (z : Bool) (s : Sigma C ⊕ E → Bool)
    (score : (Sigma C ⊕ E → Bool) → ℝ) {B D c A F R T : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hcA : 0 ≤ c*A) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (degree : (Finset.univ.filter fun e => (l e).1 = v).card +
      (Finset.univ.filter fun e => (r e).1 = v).card ≤ 3)
    (expansion : ∀ u, |score u-((∏ i, f i (fun q => u (.inl ⟨i,q⟩)))+interaction l r B D u)| ≤ T)
    (rest : |(∏ i ∈ Finset.univ.erase v, f i (fun q => s (.inl ⟨i,q⟩)))-1| ≤ 1/8)
    (marginal : 2*c*A-2*R-6*F ≤ f v (fun _ => z)-f v (fun q => s (.inl ⟨v,q⟩))) :
    7/4*c*A - 9/4*R - 27/4*F - 6*max B D - 2*T ≤ score (repair v z s) - score s := by
  let m := ∏ i ∈ Finset.univ.erase v, f i (fun q => s (.inl ⟨i,q⟩))
  have lo : 7/8 ≤ m := by linarith only [(abs_le.mp rest).1]
  have hi : m ≤ 9/8 := by linarith only [(abs_le.mp rest).2]
  have inc := mul_le_mul_of_nonneg_right marginal (show 0 ≤ m by linarith)
  have weighted : 7/4*c*A - 9/4*R - 27/4*F ≤
      (f v (fun _ => z)-f v (fun q => s (.inl ⟨v,q⟩)))*m := by
    nlinarith only [inc,mul_le_mul_of_nonneg_left lo hcA,
      mul_le_mul_of_nonneg_left hi hF,mul_le_mul_of_nonneg_left hi hR]
  have pro := product_change f v z s
  change _ = (f v (fun _ => z)-f v (fun q => s (.inl ⟨v,q⟩)))*m at pro
  have e1 := (abs_le.mp (expansion (repair v z s))).1
  have e2 := (abs_le.mp (expansion s)).2
  have e3 := (abs_le.mp (bridge_loss l r v z s hB hD degree)).1
  linarith only [e1,e2,e3,weighted,pro]

def fieldCycles [∀ i, DecidableEq (C i)] (g : (i : V) → LinearCycle (C i))
    (d : (i : V) → C i) (θ : ℝ) (i : V) : LinearCycle (C i) :=
  FieldResponse.withField (g i) (d i) θ

noncomputable def probability [Fintype V] [∀ i, Fintype (C i)] [Fintype E] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (g : (i : V) → LinearCycle (C i))
    (h : Bridges (Sigma C) E) (s : Sigma C ⊕ E → Bool) : ℝ :=
  (2:ℝ)^Fintype.card (Sigma C ⊕ E) * ((sharedLaw μ).prod (privateLaw μ)).real
    (readout (flatten g) h ⁻¹' {s})

theorem linear_gain [Fintype V] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [Fintype E] [DecidableEq E] (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : (i : V) → LinearCycle (C i)) (d : (i : V) → C i) (θ : ℝ) (h : Bridges (Sigma C) E)
    (v : V) (s : Sigma C ⊕ E → Bool) (z : Bool)
    {a b c ax bx cx C₀ D G t t' cν : ℝ} (hc : 0 ≤ cν)
    (H : BridgeExpansion.Homogeneous (flatten (fieldCycles g d θ)) h a b c ax bx cx)
    (P : FixedBridges.Parameters μ (flatten (fieldCycles g d θ)) h C₀ D G t t')
    (hp : ∀ x q, q = h.left x ∨ q = h.right x → q ≠ (flatten (fieldCycles g d θ)).predecessor q)
    (m : ℕ) (hm : Fintype.card (Sigma C) ≤ m) (hn : Fintype.card E ≤ m)
    (ht : t' ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1)
    (hcycle : CycleRepair.OneCycle (g v).predecessor) (hinj : Function.Injective (g v).predecessor)
    (hfix : ∀ q, (g v).predecessor q ≠ q)
    (hts : ∃ q, s (.inl ⟨v,q⟩) = true) (hfs : ∃ q, s (.inl ⟨v,q⟩) = false)
    (hκ : ∀ q, cν/2*Truncation.mean μ t ≤
      CycleCoefficient.kappa μ ((g v).a ((g v).predecessor q)) ((g v).a q) ((g v).b q) ((g v).c q))
    (degree : (Finset.univ.filter fun e => (h.left e).1 = v).card +
      (Finset.univ.filter fun e => (h.right e).1 = v).card ≤ 3) :
    let A := Truncation.mean μ t
    let X := 12*D*Fintype.card (C v)*A
    let wB := weight μ a b c ax (-cx) bx
    let wC := weight μ a b c ax bx cx
    0 ≤ wB → 0 ≤ wC → Real.exp X ≤ 3/2 →
    (|(∏ i ∈ Finset.univ.erase v, normalized μ (fieldCycles g d θ i) (fun q => s (.inl ⟨i,q⟩)))-1| ≤ 1/8) →
    6*max wB wC + 27/4*G*|θ| ≤ cν*A/2 →
    9/4*(X^2*Real.exp X) + 2*(BridgeRemainder.constant D*(m:ℝ)^2*A*Truncation.joint μ t t') ≤ cν*A/4 →
    cν*A ≤ probability μ (fieldCycles g d θ) h (repair v z s) - probability μ (fieldCycles g d θ) h s := by
  intro A X wB wC hB hD hsmall hrest hcost hrem
  let f := fun (i : V) (u : C i → Bool) => normalized μ (fieldCycles g d θ i) u
  let T := BridgeRemainder.constant D*(m:ℝ)^2*A*Truncation.joint μ t t'
  have hA : 0 ≤ A := Truncation.mean_nonneg μ P.nonneg_t
  have marg := CycleRepair.marginal_gain μ P.symmetry (g v) (d v) θ
    (fun q => s (.inl ⟨v,q⟩)) z hcycle hinj hfix hts hfs
    P.lipschitz P.nonneg_G P.nonneg_t P.one_le_C P.coeff_scale P.le_C
    (fun i => P.coeff_cell ⟨v,i⟩) (mul_nonneg (div_nonneg hc (by norm_num)) hA) hκ hsmall
  change 4*(cν/2*A)-2*(X^2*Real.exp X)-6*G*|θ| ≤ _ at marg
  have expansion (u) : |probability μ (fieldCycles g d θ) h u -
      ((∏ i, f i (fun q => u (.inl ⟨i,q⟩)))+interaction h.left h.right wB wC u)| ≤ T := by
    have est := BridgeExpansion.normalized_block_bound μ (fieldCycles g d θ) h u H P hp m hm hn ht hsize
    simp only [probability,interaction,endpoints, ← add_sub_assoc]
    exact est
  have result := gain f h.left h.right v z s (probability μ (fieldCycles g d θ) h)
    hB hD (mul_nonneg hc hA) (mul_nonneg P.nonneg_G (abs_nonneg θ))
    (mul_nonneg (sq_nonneg X) (Real.exp_pos X).le) degree expansion hrest
    (show 2*cν*A-2*(X^2*Real.exp X)-6*(G*|θ|) ≤
      f v (fun _ => z)-f v (fun q => s (.inl ⟨v,q⟩)) by
      dsimp only [f, fieldCycles]
      linarith only [marg])
  dsimp only [T] at result
  linarith only [result,hcost,hrem]

end MostLikelyDelaunay.NonconstantBlock
