-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.Pattern
import MostLikelyDelaunay.Truncation

open MeasureTheory
open scoped ENNReal BigOperators

namespace MostLikelyDelaunay.NearTie

open BlockLaw CellTests

private theorem window (μ : Measure ℝ) {G τ : ℝ} (hG : 0 ≤ G)
    (hdom : μ ≤ ENNReal.ofReal G • volume) (v : ℝ) :
    μ {x | |v-x| ≤ τ} ≤ ENNReal.ofReal (2*G*τ) := by
  have hset : {x | |v-x| ≤ τ} = Set.Icc (v-τ) (v+τ) := by
    ext x
    simp only [Set.mem_ofPred_eq, abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  rw [hset]
  apply (hdom _).trans
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Icc, ← ENNReal.ofReal_mul hG]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

private theorem fibre_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set (X × Y)} (hm : MeasurableSet S) (k : ℝ≥0∞)
    (slice : ∀ x, Q (Prod.mk x ⁻¹' S) ≤ k) : (P.prod Q) S ≤ k := by
  rw [Measure.prod_apply hm]
  exact (lintegral_mono slice).trans_eq (by simp)

variable {I E : Type*} [Fintype I] [Fintype E]

theorem single (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ : Measure (Shared I)) [IsProbabilityMeasure ρ]
    {G τ : ℝ} (hG : 0 ≤ G) (hdom : μ ≤ ENNReal.ofReal G • volume) (ht : 0 ≤ τ)
    (g : LinearCycle I) (h : Bridges I E) (j : I ⊕ E) :
    (ρ.prod (privateLaw μ)).real {v | |Pattern.value g h v j| ≤ τ} ≤ 2*G*τ := by
  have hm : MeasurableSet {v | |Pattern.value g h v j| ≤ τ} := measurableSet_le (Pattern.measurable_value g h j).norm measurable_const
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp
  apply fibre_bound ρ (privateLaw μ) hm
  intro z
  cases j with
  | inl i =>
    let v := level g z i
    let A := {x : ℝ | |v-x| ≤ τ}
    have mA : MeasurableSet A := measurableSet_le (measurable_const.sub measurable_id).norm measurable_const
    have mp : MeasurePreserving (fun r : Private I E => r.1 i) (privateLaw μ) μ :=
      (measurePreserving_eval (fun _ : I => μ) i).comp measurePreserving_fst
    change (privateLaw μ) ((fun r : Private I E => r.1 i) ⁻¹' A) ≤ _
    rw [mp.measure_preimage mA.nullMeasurableSet]
    exact window μ hG hdom v
  | inr e =>
    let S := {r : ℝ × ℝ | |bridgeValue h e z r| ≤ τ}
    have mS : MeasurableSet S := by
      apply measurableSet_le _ measurable_const
      dsimp [bridgeValue]
      fun_prop
    have mp : MeasurePreserving (fun r : Private I E => r.2 e) (privateLaw μ) (μ.prod μ) :=
      (measurePreserving_eval (fun _ : E => μ.prod μ) e).comp measurePreserving_snd
    change (privateLaw μ) ((fun r : Private I E => r.2 e) ⁻¹' S) ≤ _
    rw [mp.measure_preimage mS.nullMeasurableSet]
    apply fibre_bound μ μ mS
    intro x
    exact window μ hG hdom (h.a e*x + h.b e*z.2 (h.left e) - h.c e*z.2 (h.right e))

theorem block (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ : Measure (Shared I)) [IsProbabilityMeasure ρ]
    {G τ : ℝ} (hG : 0 ≤ G) (hdom : μ ≤ ENNReal.ofReal G • volume) (ht : 0 ≤ τ)
    (g : LinearCycle I) (h : Bridges I E) :
    (ρ.prod (privateLaw μ)).real {v | ∃ j, |Pattern.value g h v j| ≤ τ} ≤
      2*G*Fintype.card (I ⊕ E)*τ := by
  rw [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _j : I ⊕ E, 2*G*τ := Finset.sum_le_sum fun j _ => single μ ρ hG hdom ht g h j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem transported {Ω B : Type*} [MeasurableSpace Ω] [Fintype B] (P : Measure Ω)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {I E : B → Type*} [∀ b, Fintype (I b)] [∀ b, Fintype (E b)]
    (ρ : (b : B) → Measure (Shared (I b))) [∀ b, IsProbabilityMeasure (ρ b)]
    {G τ : ℝ} (hG : 0 ≤ G) (hdom : μ ≤ ENNReal.ofReal G • volume) (ht : 0 ≤ τ)
    (g : (b : B) → LinearCycle (I b)) (h : (b : B) → Bridges (I b) (E b))
    (state : (b : B) → Ω → Shared (I b) × Private (I b) (E b))
    (law : ∀ b, MeasurePreserving (state b) P ((ρ b).prod (privateLaw μ))) :
    P.real {ω | ∃ b j, |Pattern.value (g b) (h b) (state b ω) j| ≤ τ} ≤
      2*G*(∑ b, Fintype.card (I b ⊕ E b):ℕ)*τ := by
  rw [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ b, 2*G*Fintype.card (I b ⊕ E b)*τ := by
      apply Finset.sum_le_sum
      intro b _
      let S := {v | ∃ j, |Pattern.value (g b) (h b) v j| ≤ τ}
      have mS : MeasurableSet S := by
        dsimp only [S]
        rw [Set.ofPred_exists]
        exact MeasurableSet.iUnion fun j => measurableSet_le (Pattern.measurable_value (g b) (h b) j).norm measurable_const
      change P.real (state b ⁻¹' S) ≤ _
      rw [(law b).measureReal_preimage mS.nullMeasurableSet]
      exact block μ (ρ b) hG hdom ht (g b) (h b)
    _ = _ := by rw [Nat.cast_sum, ← Finset.sum_mul, ← Finset.mul_sum]

end MostLikelyDelaunay.NearTie
