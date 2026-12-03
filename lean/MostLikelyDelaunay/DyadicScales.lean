-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.BridgeWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped Topology

namespace MostLikelyDelaunay.DyadicScales

open Truncation

noncomputable def scale (j : ℕ) : ℝ := (1/2)^j

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_antitone : Antitone scale := by
  intro j k h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem scale_le_one (j : ℕ) : scale j ≤ 1 := by
  simpa [scale] using scale_antitone (Nat.zero_le j)

theorem mean_one_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    0 < mean μ 1 :=
  (BridgeWeights.joint_pos μ (t := 1) (s := 1) zero_lt_one zero_lt_one).trans_le
    (joint_le_mean_right μ zero_le_one zero_le_one)

theorem mean_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : mean μ 1*t ≤ mean μ t := by
  unfold mean
  rw [← integral_mul_const]
  apply integral_mono ((integrable_clip μ zero_le_one).mul_const _) (integrable_clip μ ht)
  intro x
  change min (1*|x|) 1 * t ≤ min (t*|x|) 1
  rw [one_mul]
  apply le_min
  · simpa only [mul_comm t] using mul_le_mul_of_nonneg_right (min_le_left |x| 1) ht
  · exact (mul_le_mul_of_nonneg_right (min_le_right |x| 1) ht).trans (by simpa using ht1)

theorem mean_doubling (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    mean μ (2*t) ≤ 2*mean μ t := by
  unfold mean
  rw [← integral_const_mul]
  apply integral_mono (integrable_clip μ (mul_nonneg (by norm_num) ht))
    ((integrable_clip μ ht).const_mul 2)
  intro x
  change min (2*t*|x|) 1 ≤ 2*min (t*|x|) 1
  by_cases h : t*|x| ≤ 1
  · rw [min_eq_left h, ← mul_assoc]
    exact min_le_left ..
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right ..).trans (by norm_num)

theorem mean_scale_tends_to_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n => mean μ (scale n)) atTop (𝓝 0) := by
  have hs : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => clip (scale n) x) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun n => (measurable_clip _).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg (scale_pos n).le _)] using
        clip_le_one (scale n) x)
    (Eventually.of_forall fun x => by
      simpa only [clip, zero_mul, min_eq_left zero_le_one] using
        ((hs.mul_const |x|).min (tendsto_const_nhds (x := (1:ℝ)))))
  simpa only [mean,integral_zero] using h

structure CrossingPair (μ : Measure ℝ) (a c : ℝ) (J j k : ℕ) : Prop where
  lower_index : 3 ≤ j
  order : j ≤ k
  cap : k ≤ J
  cycle_lower : a/2 < mean μ (scale j)
  cycle_upper : mean μ (scale j) ≤ a
  bridge_lower : c*a/4 < mean μ (scale k)
  bridge_upper : mean μ (scale k) ≤ c*a/2
  cycle_prior : ∀ i < j, a < mean μ (scale i)
  bridge_prior : ∀ i < k, c*a/2 < mean μ (scale i)

theorem exists_crossing_pair (μ : Measure ℝ) [IsProbabilityMeasure μ] {a c : ℝ} {J : ℕ}
    (ha : 0 < a) (_hc : 0 < c) (hc1 : c ≤ 1) (hstart : a < mean μ 1 / 4)
    (hend : mean μ (scale J) ≤ c*a/2) : ∃ j k, CrossingPair μ a c J j k := by
  classical
  let A := fun i => mean μ (scale i)
  have hmono : Antitone A := fun i j h =>
    mean_mono μ (scale_pos j).le (scale_pos i).le (scale_antitone h)
  have initial : a < A 2 := by
    have h := mean_lower μ (t := 1/4) (by norm_num) (by norm_num)
    have hs : scale 2 = 1/4 := by norm_num [scale]
    change a < mean μ (scale 2)
    rw [hs]
    linarith
  have hcsmall : c*a/2 ≤ a := by nlinarith [mul_le_mul_of_nonneg_right hc1 ha.le]
  have p : ∃ i, A i ≤ a := ⟨J,hend.trans hcsmall⟩
  have q : ∃ i, A i ≤ c*a/2 := ⟨J,hend⟩
  let j := Nat.find p
  let k := Nat.find q
  have hj : A j ≤ a := Nat.find_spec p
  have hk : A k ≤ c*a/2 := Nat.find_spec q
  have jp : ∀ i < j, a < A i := fun i hi => lt_of_not_ge (Nat.find_min p hi)
  have kp : ∀ i < k, c*a/2 < A i := fun i hi => lt_of_not_ge (Nat.find_min q hi)
  have hj3 : 3 ≤ j := by
    by_contra! hn
    exact (not_lt_of_ge hj) (initial.trans_le (hmono (by omega)))
  have hjk : j ≤ k := Nat.find_min' p (hk.trans hcsmall)
  have half {i : ℕ} {u : ℝ} (hi : 0 < i) (hp : ∀ v < i, u < A v) : u/2 < A i := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have h := mean_doubling μ (scale_pos (v+1)).le
    rw [show 2*scale (v+1) = scale v by unfold scale; rw [pow_succ]; ring] at h
    have hu := hp v (Nat.lt_succ_self v)
    change u < mean μ (scale v) at hu
    change u/2 < mean μ (scale (v+1))
    linarith
  have hhalf := half (i := k) (by omega) kp
  exact ⟨j,k,hj3,hjk,Nat.find_min' q hend,half (by omega) jp,hj,by linarith,hk,jp,kp⟩

theorem separation (μ : Measure ℝ) [IsProbabilityMeasure μ] {a c : ℝ} {J j k : ℕ}
    (hc : 0 < c) (P : CrossingPair μ a c J j k) :
    joint μ (scale j) (scale k) < c*mean μ (scale j) := by
  have hi := joint_le_mean_right μ (scale_pos j).le (scale_pos k).le
  nlinarith only [hi, P.bridge_upper, mul_lt_mul_of_pos_left P.cycle_lower hc]

theorem product_margin (μ : Measure ℝ) [IsProbabilityMeasure μ] {a c : ℝ} {J j k : ℕ}
    (ha : 0 < a) (hc : 0 < c) (P : CrossingPair μ a c J j k) :
    c*a^2/8 < mean μ (scale j)*mean μ (scale k) ∧
      c*a^2/8 < joint μ (scale j) (scale k) := by
  have h := mul_lt_mul_of_pos_right P.cycle_lower
    (lt_trans (by positivity : 0 < c*a/4) P.bridge_lower)
  have h' := mul_lt_mul_of_pos_left P.bridge_lower (by positivity : 0 < a/2)
  have H : c*a^2/8 < mean μ (scale j)*mean μ (scale k) := by nlinarith only [h,h']
  exact ⟨H,H.trans_le (means_le_joint μ (scale_pos j).le (scale_pos k).le)⟩

theorem scale_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {a c : ℝ} {J j k : ℕ} (P : CrossingPair μ a c J j k) : scale j ≤ a/mean μ 1 := by
  apply (le_div_iff₀ (mean_one_pos μ)).mpr
  rw [mul_comm]
  exact (mean_lower μ (scale_pos j).le (scale_le_one j)).trans P.cycle_upper

end MostLikelyDelaunay.DyadicScales
