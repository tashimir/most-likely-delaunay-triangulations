-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SamplingMoments

namespace MostLikelyDelaunay.SamplingHistogram

open SamplingMoments
open scoped BigOperators

variable {T : Type*} [Fintype T] [DecidableEq T]

noncomputable def frequency (n : ℕ) (t : T) (xs : List T) : ℝ := (xs.count t : ℝ) / n

noncomputable def energy (p : T → ℝ) (n : ℕ) (xs : List T) : ℝ :=
  ∑ t, (frequency n t xs - p t)^2

theorem energy_mean (p : T → ℝ) (total : ∑ a, p a = 1) {n : ℕ} (hn : 0 < n) :
    expect p n (energy p n) = (1 - ∑ t, (p t)^2) / n := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have each (t : T) (xs : List T) :
      (frequency n t xs - p t)^2 = ((n : ℝ)^2)⁻¹ * (deviation p t n xs)^2 := by
    dsimp [frequency, deviation]; field_simp
  change expect p n (fun xs => ∑ t, (frequency n t xs - p t)^2) = _
  simp only [each, expect_sum p n (fun t xs => ((n : ℝ)^2)⁻¹ * (deviation p t n xs)^2),
    expect_scale, deviation_second p total]
  have term (t : T) : ((n : ℝ)^2)⁻¹ * ((n : ℝ) * (p t * (1-p t))) =
      (p t - (p t)^2) / n := by field_simp
  simp only [term, ← Finset.sum_div, Finset.sum_sub_distrib, total]

theorem energy_mean_le (p : T → ℝ) (total : ∑ a, p a = 1) {n : ℕ} (hn : 0 < n) :
    expect p n (energy p n) ≤ 1 / n := by
  rw [energy_mean p total hn]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg (p i))) (by positivity)

theorem squared_error_le_energy (p : T → ℝ) (n : ℕ) (t : T) (xs : List T) :
    (frequency n t xs - p t)^2 ≤ energy p n xs :=
  Finset.single_le_sum (fun (i : T) _ => sq_nonneg (frequency n i xs - p i)) (Finset.mem_univ t)

open Classical in

noncomputable def failure (p : T → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  expect p n (fun xs => if ∃ t, u < |frequency n t xs - p t| then 1 else 0)

theorem failure_bound (p : T → ℝ) (total : ∑ a, p a = 1) (pos : ∀ a, 0 ≤ p a)
    {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    failure p n u ≤ 1 / ((n : ℝ)*u^2) := by
  classical
  have point (xs : List T) : u^2 * (if ∃ t, u < |frequency n t xs - p t| then 1 else 0)
      ≤ energy p n xs := by
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      rw [mul_one]
      have small : u^2 ≤ |frequency n a xs - p a|^2 := by gcongr
      rw [sq_abs] at small
      exact small.trans (squared_error_le_energy p n a xs)
    · rw [mul_zero]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have avg := expect_mono p pos n _ _ (fun xs _ => point xs)
  rw [expect_scale] at avg
  change u^2 * failure p n u ≤ _ at avg
  have combined := avg.trans (energy_mean_le p total hn)
  have nh : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ (mul_pos nh (sq_pos_of_pos hu))).2
  have h := (le_div_iff₀ nh).1 combined
  linarith only [show failure p n u * ((n : ℝ) * u^2) = (u^2 * failure p n u) * n by ring, h]

end MostLikelyDelaunay.SamplingHistogram
