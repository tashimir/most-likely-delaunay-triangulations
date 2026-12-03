-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.Truncation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace MostLikelyDelaunay.LocalMajorants

open Truncation

abbrev Pair := ℝ × ℝ
abbrev TwoPairs := Pair × Pair

noncomputable def cell (C G t θ : ℝ) (r : Pair) : ℝ :=
  2 * C * (clip t r.1 + clip t r.2) + 2 * G * |θ|

noncomputable def bridge (C t' : ℝ) (r : TwoPairs) : ℝ :=
  2 * C * (clip t' r.1.2 + clip t' r.2.2)

private noncomputable def S (t : ℝ) (r : Pair) : ℝ := clip t r.1 + clip t r.2
private noncomputable def V (t' : ℝ) (r : Pair) : ℝ := clip t' r.2
private noncomputable def SV (t t' : ℝ) (r : Pair) : ℝ := S t r * V t' r

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

private theorem intS {t : ℝ} (ht : 0 ≤ t) : Integrable (S t) (μ.prod μ) :=
  ((integrable_clip μ ht).comp_fst μ).add ((integrable_clip μ ht).comp_snd μ)

private theorem intV {t' : ℝ} (ht' : 0 ≤ t') : Integrable (V t') (μ.prod μ) :=
  (integrable_clip μ ht').comp_snd μ

private theorem intSV {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    Integrable (SV t t') (μ.prod μ) := by
  apply (intS μ ht).mul_bdd (c := 1) (intV μ ht').aestronglyMeasurable
  filter_upwards with r
  exact (abs_of_nonneg (clip_nonneg ht' r.2)).le.trans (clip_le_one t' r.2)

private theorem meanS {t : ℝ} (ht : 0 ≤ t) :
    (∫ r, S t r ∂μ.prod μ) = 2 * mean μ t := by
  unfold S
  rw [integral_add ((integrable_clip μ ht).comp_fst μ) ((integrable_clip μ ht).comp_snd μ),
      integral_fun_fst, integral_fun_snd]
  simp [mean, two_mul]

private theorem meanV (t' : ℝ) : (∫ r, V t' r ∂μ.prod μ) = mean μ t' := by
  simp [V, mean, integral_fun_snd]

private theorem meanSV {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    (∫ r, SV t t' r ∂μ.prod μ) = mean μ t * mean μ t' + joint μ t t' := by
  have hh : SV t t' = fun r : Pair =>
      (clip t r.1 * clip t' r.2) + (clip t r.2 * clip t' r.2) := by
    funext r
    exact add_mul _ _ _
  rw [hh, integral_add ((integrable_clip μ ht).mul_prod (integrable_clip μ ht'))
    ((integrable_clip_mul μ ht ht').comp_snd μ), integral_prod_mul (clip t) (clip t'),
    integral_fun_snd (fun x => clip t x * clip t' x)]
  simp [mean, joint]

theorem measurable_cell (C G t θ : ℝ) : Measurable (cell C G t θ) :=
  (measurable_const.mul (((measurable_clip t).comp measurable_fst).add
    ((measurable_clip t).comp measurable_snd))).add measurable_const

theorem measurable_bridge (C t' : ℝ) : Measurable (bridge C t') :=
  measurable_const.mul (((measurable_clip t').comp (measurable_snd.comp measurable_fst)).add
    ((measurable_clip t').comp (measurable_snd.comp measurable_snd)))

theorem cell_exact {t : ℝ} (ht : 0 ≤ t) (C G θ : ℝ) :
    (∫ r, cell C G t θ r ∂μ.prod μ) = 4 * C * mean μ t + 2 * G * |θ| := by
  change (∫ r : Pair, 2 * C * S t r + 2 * G * |θ| ∂μ.prod μ) = _
  rw [integral_add ((intS μ ht).const_mul (2*C)) (integrable_const _),
    integral_const_mul, meanS μ ht]
  simp
  ring

theorem cell_bound {t C G θ : ℝ} (ht : 0 ≤ t) (hG : 0 ≤ G) (hGC : G ≤ C)
    (hθ : |θ| ≤ mean μ t) :
    (∫ r, cell C G t θ r ∂μ.prod μ) ≤ 6 * C * mean μ t := by
  rw [cell_exact μ ht]
  nlinarith [mul_le_mul hθ hGC hG (mean_nonneg μ ht)]

theorem one_exact {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (C : ℝ) :
    (∫ r : TwoPairs, bridge C t' r * cell C 0 t 0 r.1 ∂(μ.prod μ).prod (μ.prod μ)) =
      4 * C^2 * (joint μ t t' + 3 * mean μ t * mean μ t') := by
  have hh : (fun r : TwoPairs => bridge C t' r * cell C 0 t 0 r.1) =
      fun r => (4 * C^2) * (SV t t' r.1 + S t r.1 * V t' r.2) := by
    funext r
    simp [bridge, cell, SV, S, V]
    ring
  rw [hh, integral_const_mul, integral_add ((intSV μ ht ht').comp_fst (μ.prod μ))
    ((intS μ ht).mul_prod (intV μ ht')), integral_fun_fst, integral_prod_mul (S t) (V t'),
    meanSV μ ht ht', meanS μ ht, meanV μ t']
  rw [show (μ.prod μ).real Set.univ = 1 by simp, one_smul]
  ring

theorem one_bound {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (C : ℝ) :
    (∫ r : TwoPairs, bridge C t' r * cell C 0 t 0 r.1 ∂(μ.prod μ).prod (μ.prod μ)) ≤
      16 * C^2 * joint μ t t' := by
  rw [one_exact μ ht ht']
  have h := mul_le_mul_of_nonneg_left (means_le_joint μ ht ht') (sq_nonneg C)
  nlinarith only [h]

theorem one_right_exact {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (C : ℝ) :
    (∫ r : TwoPairs, bridge C t' r * cell C 0 t 0 r.2 ∂(μ.prod μ).prod (μ.prod μ)) =
      4 * C^2 * (joint μ t t' + 3 * mean μ t * mean μ t') := by
  have hs := integral_prod_swap (μ := μ.prod μ) (ν := μ.prod μ)
    (fun r : TwoPairs => bridge C t' r * cell C 0 t 0 r.1)
  have he : ∀ r : TwoPairs, bridge C t' r.swap = bridge C t' r := by
    intro r
    unfold bridge
    rw [Prod.fst_swap, Prod.snd_swap, add_comm]
  simp only [he, Prod.fst_swap] at hs
  exact hs.trans (one_exact μ ht ht' C)

theorem one_right_bound {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (C : ℝ) :
    (∫ r : TwoPairs, bridge C t' r * cell C 0 t 0 r.2 ∂(μ.prod μ).prod (μ.prod μ)) ≤
      16 * C^2 * joint μ t t' := by
  rw [one_right_exact μ ht ht']
  rw [← one_exact μ ht ht']
  exact one_bound μ ht ht' C

theorem two_exact {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (C : ℝ) :
    (∫ r : TwoPairs, bridge C t' r * cell C 0 t 0 r.1 * cell C 0 t 0 r.2
      ∂(μ.prod μ).prod (μ.prod μ)) =
      32 * C^3 * mean μ t * (joint μ t t' + mean μ t * mean μ t') := by
  have hh : (fun r : TwoPairs => bridge C t' r * cell C 0 t 0 r.1 * cell C 0 t 0 r.2) =
      fun r => (8 * C^3) * (SV t t' r.1 * S t r.2 + S t r.1 * SV t t' r.2) := by
    funext r
    simp [bridge, cell, SV, S, V]
    ring
  rw [hh, integral_const_mul, integral_add ((intSV μ ht ht').mul_prod (intS μ ht))
    ((intS μ ht).mul_prod (intSV μ ht ht')), integral_prod_mul (SV t t') (S t),
    integral_prod_mul (S t) (SV t t'), meanSV μ ht ht', meanS μ ht]
  ring

theorem two_bound {t t' C : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hC : 0 ≤ C) :
    (∫ r : TwoPairs, bridge C t' r * cell C 0 t 0 r.1 * cell C 0 t 0 r.2
      ∂(μ.prod μ).prod (μ.prod μ)) ≤ 64 * C^3 * joint μ t t' * mean μ t := by
  rw [two_exact μ ht ht']
  have h := mul_le_mul_of_nonneg_left (means_le_joint μ ht ht')
    (mul_nonneg (pow_nonneg hC 3) (mean_nonneg μ ht))
  nlinarith only [h]

end MostLikelyDelaunay.LocalMajorants
