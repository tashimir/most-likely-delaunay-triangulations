-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Set
open scoped ENNReal

namespace MostLikelyDelaunay.HeavyTailsArcsine

noncomputable def angleLaw : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Ioc (-Real.pi) Real.pi)

noncomputable def arcsine (r u : ℝ) : ℝ≥0∞ :=
  if |u| < r then ENNReal.ofReal (1 / (Real.pi * Real.sqrt (r ^ 2 - u ^ 2))) else 0

instance isProbability : IsProbabilityMeasure angleLaw := ⟨by
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity),
    show 1 / (2 * Real.pi) * (Real.pi - -Real.pi) = 1 by field_simp; ring]
  exact ENNReal.ofReal_one⟩

theorem measurable_arcsine : Measurable (fun p : ℝ × ℝ => arcsine p.1 p.2) := by
  unfold arcsine
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_fst) (by fun_prop) measurable_const

private theorem image_cos {r : ℝ} (hr : 0 < r) :
    (fun θ => r * Real.cos θ) '' Ioo 0 Real.pi = Ioo (-r) r := by
  ext u
  constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    have c1 : Real.cos θ < 1 := by
      have := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0:ℝ) ∈ Icc 0 Real.pi)
        ⟨h0.le, hπ.le⟩ h0
      rwa [Real.cos_zero] at this
    have c2 : -1 < Real.cos θ := by
      have := Real.strictAntiOn_cos ⟨h0.le, hπ.le⟩
        (⟨Real.pi_pos.le, le_rfl⟩ : Real.pi ∈ Icc 0 Real.pi) hπ
      rwa [Real.cos_pi] at this
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hd1 : -1 < u / r := by rw [lt_div_iff₀ hr]; linarith
    have hd2 : u / r < 1 := by rw [div_lt_iff₀ hr]; linarith
    refine ⟨Real.arccos (u / r), ⟨Real.arccos_pos.2 hd2, Real.arccos_lt_pi.2 hd1⟩, ?_⟩
    simp only
    rw [Real.cos_arccos hd1.le hd2.le]
    field_simp

private theorem injOn_cos {r : ℝ} (hr : 0 < r) : InjOn (fun θ => r * Real.cos θ) (Ioo 0 Real.pi) := by
  intro a ha b hb h
  have : Real.cos a = Real.cos b := by simpa [hr.ne'] using h
  exact Real.injOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ this

private theorem change {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal |r * -Real.sin θ| * g (r * Real.cos θ) =
      ∫⁻ u in Ioo (-r) r, g u := by
  rw [← image_cos hr, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul r).hasDerivWithinAt) (injOn_cos hr) g]

theorem angle_projection {r : ℝ} (hr : 0 < r) {A : Set ℝ} (hA : MeasurableSet A) :
    angleLaw {θ | r * Real.cos θ ∈ A} = ∫⁻ u in A, arcsine r u := by
  set S := {θ : ℝ | r * Real.cos θ ∈ A} with hSdef
  have hS : MeasurableSet S := (continuous_const.mul Real.continuous_cos).measurable hA
  have pt : ∀ θ ∈ Ioo 0 Real.pi, S.indicator 1 θ = ENNReal.ofReal |r * -Real.sin θ| *
      A.indicator (fun u => ENNReal.ofReal (1 / Real.sqrt (r ^ 2 - u ^ 2))) (r * Real.cos θ) := by
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hq : Real.sqrt (r ^ 2 - (r * Real.cos θ) ^ 2) = r * Real.sin θ := by
      rw [show r ^ 2 - (r * Real.cos θ) ^ 2 = (r * Real.sin θ) ^ 2 by
        linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq θ]
      exact Real.sqrt_sq (by positivity)
    by_cases hm : r * Real.cos θ ∈ A
    · rw [indicator_of_mem (show θ ∈ S from hm), indicator_of_mem hm, hq,
        ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_neg, abs_of_pos hr, abs_of_pos hs,
        show r * Real.sin θ * (1 / (r * Real.sin θ)) = 1 by field_simp]
      simp
    · rw [indicator_of_notMem (show θ ∉ S from hm), indicator_of_notMem hm, mul_zero]
  have half : volume (S ∩ Ioo 0 Real.pi) =
      ∫⁻ u in Ioo (-r) r, A.indicator (fun u => ENNReal.ofReal (1 / Real.sqrt (r ^ 2 - u ^ 2))) u := by
    rw [← change hr, ← Measure.restrict_apply hS, ← lintegral_indicator_one hS]
    exact setLIntegral_congr_fun measurableSet_Ioo pt
  have neg : S ∩ Ioo (-Real.pi) 0 = (fun x => -1 * x) ⁻¹' (S ∩ Ioo 0 Real.pi) := by
    ext θ
    simp only [hSdef, mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_preimage, neg_mul, one_mul,
      Real.cos_neg]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  have other : volume (S ∩ Ioo (-Real.pi) 0) = volume (S ∩ Ioo 0 Real.pi) := by
    rw [neg, Real.volume_preimage_mul_left (by norm_num)]; norm_num
  have ioc : ∀ a b : ℝ, volume (S ∩ Ioc a b) = volume (S ∩ Ioo a b) :=
    fun a b => measure_congr (ae_eq_set_inter (Filter.EventuallyEq.refl _ S) Ioo_ae_eq_Ioc.symm)
  have total : volume (S ∩ Ioc (-Real.pi) Real.pi) = 2 * volume (S ∩ Ioo 0 Real.pi) := by
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos] : -Real.pi ≤ 0) Real.pi_pos.le,
      inter_union_distrib_left,
      measure_union (Set.disjoint_left.2 fun x h1 h2 => absurd h2.2.1 (not_lt.2 h1.2.2))
        (hS.inter measurableSet_Ioc), ioc, ioc, other, two_mul]
  have rhs : ∫⁻ u in A, arcsine r u = ENNReal.ofReal (1 / Real.pi) *
      ∫⁻ u in Ioo (-r) r, A.indicator (fun u => ENNReal.ofReal (1 / Real.sqrt (r ^ 2 - u ^ 2))) u := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hA,
      ← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext u
    by_cases hu : u ∈ Ioo (-r) r
    · have hu' : |u| < r := abs_lt.2 hu
      rw [indicator_of_mem hu]
      by_cases ha : u ∈ A
      · rw [indicator_of_mem ha, indicator_of_mem ha, arcsine, ite_eq_left hu',
          ← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div]
      · rw [indicator_of_notMem ha, indicator_of_notMem ha, mul_zero]
    · have hu' : ¬ |u| < r := fun h => hu (abs_lt.1 h)
      rw [indicator_of_notMem hu]
      by_cases ha : u ∈ A
      · rw [indicator_of_mem ha, arcsine, ite_eq_right hu']
      · rw [indicator_of_notMem ha]
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply hS, total, half, smul_eq_mul, rhs,
    ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end MostLikelyDelaunay.HeavyTailsArcsine
