-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.BiasCalibration
import MostLikelyDelaunay.DecisionCell

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.NegativeScalar

open MostLikelyDelaunay CellTests FieldResponse Bridge DecisionCell

noncomputable def shifted (δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal δ⁻¹ • volume.restrict (Icc 1 (1+δ))

theorem shifted_apply (δ : ℝ) (s : Set ℝ) :
    shifted δ s = ENNReal.ofReal δ⁻¹ * volume (s ∩ Icc 1 (1+δ)) := by
  rw [shifted, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]

theorem shifted_Icc {δ : ℝ} (hδ : 0 < δ) : shifted δ (Icc 1 (1+δ)) = 1 := by
  rw [shifted_apply, inter_self, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
    show 1 + δ - 1 = δ by ring, inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one]

instance isProbability {δ : ℝ} [Fact (0 < δ)] : IsProbabilityMeasure (shifted δ) := by
  constructor
  have h := shifted_Icc (Fact.out : 0 < δ)
  rw [shifted_apply, inter_self] at h
  rw [shifted_apply, univ_inter, h]

theorem shifted_le (δ : ℝ) : shifted δ ≤ ENNReal.ofReal δ⁻¹ • volume := by
  refine Measure.le_iff'.2 fun s => ?_
  rw [shifted_apply, Measure.smul_apply, smul_eq_mul]
  gcongr
  exact inter_subset_left

theorem ae_mem (δ : ℝ) : ∀ᵐ x ∂shifted δ, x ∈ Icc 1 (1+δ) :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem not_symmetric {δ : ℝ} (hδ : 0 < δ) :
    ¬ MeasurePreserving (fun x : ℝ => -x) (shifted δ) (shifted δ) := by
  intro h
  have e := h.measure_preimage (measurableSet_Icc (a := (1:ℝ)) (b := 1+δ)).nullMeasurableSet
  rw [shifted_Icc hδ] at e
  have z : shifted δ ((fun x : ℝ => -x) ⁻¹' Icc 1 (1+δ)) = 0 := by
    rw [shifted_apply]
    convert mul_zero _
    convert measure_empty (μ := volume)
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_empty_iff_false, iff_false]
    intro hx
    linarith [hx.1.1, hx.2.1]
  rw [z] at e
  exact zero_ne_one e

theorem nullSingleton (δ : ℝ) : NullSingletonClass (shifted δ) := by
  constructor
  intro x
  rw [shifted_apply]
  convert mul_zero _
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

variable {ι : Type*} [Fintype ι]

theorem coords {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → Prop} (h : ∀ᵐ x ∂μ, p x) (q : ι) :
    (∀ᵐ x ∂cycleNoiseLaw μ ι, p (x.1.1 q)) ∧ (∀ᵐ x ∂cycleNoiseLaw μ ι, p (x.1.2 q)) ∧
      (∀ᵐ x ∂cycleNoiseLaw μ ι, p (x.2 q)) := by
  unfold cycleNoiseLaw
  have e := measurePreserving_eval (fun _ : ι => μ) q
  refine ⟨?_, ?_, ?_⟩
  · exact (e.comp (measurePreserving_fst.comp measurePreserving_fst)).quasiMeasurePreserving.ae h
  · exact (e.comp (measurePreserving_snd.comp measurePreserving_fst)).quasiMeasurePreserving.ae h
  · exact (e.comp measurePreserving_snd).quasiMeasurePreserving.ae h

theorem cycle_positive {δ : ℝ} [Fact (0 < δ)] (g : LinearCycle ι) (d : ι)
    (ha : 0 ≤ g.a d) (hb : 0 ≤ g.b d) (hc : 0 ≤ g.c d) (gap : 1 + δ < g.a d + g.b d + g.c d) :
    ∀ᵐ x ∂cycleNoiseLaw (shifted δ) ι, 0 < base g d x.1 - x.2 d := by
  obtain ⟨u1, v, q⟩ := coords (ae_mem δ) d
  obtain ⟨u2, -, -⟩ := coords (ae_mem δ) (g.predecessor d)
  filter_upwards [u1, u2, v, q] with x h1 h2 h3 h4
  unfold base
  nlinarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h2.1 hb,
    mul_le_mul_of_nonneg_left h3.1 hc, h4.2]

theorem zero_bias {δ : ℝ} [Fact (0 < δ)] (g : LinearCycle ι) (d : ι)
    (ha : 0 ≤ g.a d) (hb : 0 ≤ g.b d) (hc : 0 ≤ g.c d) (gap : 1 + δ < g.a d + g.b d + g.c d) :
    bias (shifted δ) g d 0 = 1 := by
  unfold bias
  rw [integral_congr_ae (g := fun _ => (1:ℝ)) ?_]
  · simp
  filter_upwards [cycle_positive g d ha hb hc gap] with x hx
  simp [testSign, hx]

theorem zero_marginal {δ : ℝ} [Fact (0 < δ)] (g : LinearCycle ι) (d : ι)
    (ha : 0 ≤ g.a d) (hb : 0 ≤ g.b d) (hc : 0 ≤ g.c d) (gap : 1 + δ < g.a d + g.b d + g.c d)
    (field : g.field d = 0) :
    cycleNoiseLaw (shifted δ) ι {x | 0 < g.value x d} = 1 := by
  have hs : MeasurableSet {x : CycleNoise ι | 0 < g.value x d} :=
    measurableSet_lt measurable_const (g.measurable_value d)
  have h : ∀ᵐ x ∂cycleNoiseLaw (shifted δ) ι, 0 < g.value x d := by
    filter_upwards [cycle_positive g d ha hb hc gap] with x hx
    simp only [LinearCycle.value, base, field] at *
    linarith
  exact (prob_compl_eq_zero_iff hs).1 (ae_iff.1 h)

theorem symmetric_zero_bias (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : LinearCycle ι) (d : ι) :
    bias μ g d 0 = 0 := by
  have h := BiasCalibration.bias_odd μ hsym g d 0
  rw [neg_zero] at h
  linarith

theorem pair_mem {δ : ℝ} [Fact (0 < δ)] :
    ∀ᵐ z ∂(shifted δ).prod (shifted δ), z.1 ∈ Icc 1 (1+δ) ∧ z.2 ∈ Icc 1 (1+δ) := by
  filter_upwards [(measurePreserving_fst (μ := shifted δ) (ν := shifted δ)).quasiMeasurePreserving.ae (ae_mem δ),
    (measurePreserving_snd (μ := shifted δ) (ν := shifted δ)).quasiMeasurePreserving.ae (ae_mem δ)] with z h1 h2
  exact ⟨h1, h2⟩

theorem bridge_negative {δ : ℝ} [Fact (0 < δ)] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (gap : (a + b) * (1 + δ) < 1 + c) {e : ℝ × ℝ} (he : e.1 ∈ Icc 1 (1+δ) ∧ e.2 ∈ Icc 1 (1+δ)) :
    response (shifted δ) a b c e = -1 := by
  unfold response
  rw [integral_congr_ae (g := fun _ => (-1:ℝ)) ?_]
  · simp
  filter_upwards [pair_mem] with z hz
  have neg : a * z.1 + b * e.1 - c * e.2 - z.2 < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hz.1.2 ha, mul_le_mul_of_nonneg_left he.1.2 hb,
      mul_le_mul_of_nonneg_left he.2.1 hc, hz.2.1]
  simp [testSign, neg, not_lt.mpr neg.le]

theorem bridge_integral {δ : ℝ} [Fact (0 < δ)] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (gap : (a + b) * (1 + δ) < 1 + c) :
    ∫ e, response (shifted δ) a b c e ∂(shifted δ).prod (shifted δ) = -1 := by
  rw [integral_congr_ae (g := fun _ => (-1:ℝ)) ?_]
  · simp
  filter_upwards [pair_mem] with e he
  exact bridge_negative ha hb hc gap he

theorem cell_sum (sh : Shape) (t : ℝ) : wa sh t + wb t + wc sh t = 1 + 2*t*(1-t)/(1+t^2) := by
  have : (1 + t^2) ≠ 0 := by positivity
  cases sh <;> simp only [wa, wb, wc] <;> field_simp <;> ring

noncomputable def width (t : ℝ) : ℝ := t^2/(1+t^2)

theorem width_pos {t : ℝ} (ht : 0 < t) : 0 < width t := by unfold width; positivity

theorem cell_gap (sh : Shape) {t t' : ℝ} (ht' : 0 < t') (hle : t' ≤ t) (ht : t ≤ 1/2) :
    1 + width t' < wa sh t + wb t + wc sh t := by
  rw [cell_sum]
  have h1 : width t' ≤ t^2 := by
    unfold width
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t', mul_le_mul hle hle ht'.le (ht'.le.trans hle)]
  have ht0 : 0 < t := ht'.trans_le hle
  have h2 : t^2 < 2*t*(1-t)/(1+t^2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) ht0]
  linarith

theorem bridge_gap {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2) :
    (wa .corner t + wb t) * (1 + width t) < 1 + wc .corner t := by
  have D : (0:ℝ) < 1 + t^2 := by positivity
  have e : 1 + wc .corner t - (wa .corner t + wb t) * (1 + width t) =
      (3*t^2 + 6*t^4 - t^3)/(1+t^2)^2 := by
    simp only [wa, wb, wc, width]
    field_simp
    ring
  have p : 0 < (3*t^2 + 6*t^4 - t^3)/(1+t^2)^2 := by
    apply div_pos _ (by positivity)
    nlinarith [mul_pos ht ht, mul_pos (mul_pos ht ht) ht, mul_pos (mul_pos ht ht) (mul_pos ht ht)]
  linarith

theorem coeff_nonneg (sh : Shape) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ wa sh t ∧ 0 ≤ wb t ∧ 0 ≤ wc sh t := by
  have D : (0:ℝ) < 1 + t^2 := by positivity
  cases sh <;> simp only [wa, wb, wc] <;> refine ⟨?_, ?_, ?_⟩ <;> apply div_nonneg _ D.le <;> nlinarith

instance widthFact {t : ℝ} [Fact (0 < t)] : Fact (0 < width t) := ⟨width_pos Fact.out⟩

theorem unbalanced_block {t t' : ℝ} [Fact (0 < t')] (hle : t' ≤ t) (ht : t ≤ 1/2) :
    shifted (width t') ≤ ENNReal.ofReal (width t')⁻¹ • volume ∧
    ¬ MeasurePreserving (fun x : ℝ => -x) (shifted (width t')) (shifted (width t')) ∧
    (∀ {κ : Type*} [Fintype κ] (g : LinearCycle κ) (d : κ) (sh : Shape),
      g.a d = wa sh t → g.b d = wb t → g.c d = wc sh t →
        bias (shifted (width t')) g d 0 = 1 ∧
        (g.field d = 0 → cycleNoiseLaw (shifted (width t')) κ {x | 0 < g.value x d} = 1)) ∧
    ∫ e, response (shifted (width t')) (wa .corner t') (wb t') (wc .corner t') e
      ∂(shifted (width t')).prod (shifted (width t')) = -1 := by
  have ht' : 0 < t' := Fact.out
  have ht0 : 0 < t := ht'.trans_le hle
  refine ⟨shifted_le _, not_symmetric (width_pos ht'), ?_, ?_⟩
  · intro κ _ g d sh ha hb hc
    obtain ⟨na, nb, nc⟩ := coeff_nonneg sh ht0.le (by linarith)
    have gap := cell_gap sh ht' hle ht
    rw [← ha, ← hb, ← hc] at gap
    rw [← ha] at na; rw [← hb] at nb; rw [← hc] at nc
    exact ⟨zero_bias g d na nb nc gap, zero_marginal g d na nb nc gap⟩
  · obtain ⟨na, nb, nc⟩ := coeff_nonneg .corner ht'.le (by linarith)
    exact bridge_integral na nb nc (bridge_gap ht' (by linarith))

end MostLikelyDelaunay.NegativeScalar
