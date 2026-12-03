-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.NormalCDF

namespace MostLikelyDelaunay.NormalBins
open MeasureTheory ProbabilityTheory Set NormalCDF

noncomputable section

theorem strict_phi : StrictMono phi := by
  intro a b hab
  have measure_ne : gaussianReal 0 1 (Ioc a b) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  have pos : 0 < (gaussianReal 0 1).real (Ioc a b) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff).2 measure_ne))
  have diff := measureReal_sdiff (μ := gaussianReal 0 1) (Iic_subset_Iic.mpr hab.le) measurableSet_Iic
  have eqn : Iic b \ Iic a = Ioc a b := by ext x; simp [and_comm]
  rw [eqn] at diff
  change (gaussianReal 0 1).real (Iic a) < (gaussianReal 0 1).real (Iic b)
  linarith

theorem continuous_phi : Continuous phi := by
  exact (LipschitzWith.of_dist_le_mul (K:=(1:NNReal)) (fun x y => by
    simpa [Real.dist_eq] using lipschitz x y)).continuous

theorem exists_cut {q k : ℕ} (hk : 0<k) (hkq : k<q) :
    ∃ x : ℝ, phi x = (k:ℝ)/q := by
  have hq : 0<q := by omega
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have lo : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hi : (k:ℝ)+1 ≤ q := by exact_mod_cast hkq
  have hp : q < 2^q := Nat.lt_two_pow_self
  have pow : (q:ℝ) ≤ (2:ℝ)^q := by exact_mod_cast hp.le
  have small : 1/(8*(2:ℝ)^q) ≤ 1/(q:ℝ) :=
    one_div_le_one_div_of_le qr (by nlinarith [show (0:ℝ)≤(2:ℝ)^q by positivity])
  obtain ⟨left,right⟩ := bracket q hq
  apply intermediate_value_univ (-(q+2:ℝ)) (q+2:ℝ) continuous_phi
  constructor
  · exact left.trans (small.trans ((div_le_div_iff_of_pos_right qr).2 lo))
  · have step : (k:ℝ)/q ≤ 1-1/(q:ℝ) := by
      field_simp
      linarith
    linarith only [right,small,step]

def bin (q : ℕ) (hq : 0<q) (x : ℝ) : Fin q :=
  ⟨min ⌊(q:ℝ)*phi x⌋₊ (q-1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

theorem mono (q : ℕ) (hq : 0<q) : Monotone (bin q hq) := by
  intro x y h
  change min ⌊(q:ℝ)*phi x⌋₊ (q-1) ≤ min ⌊(q:ℝ)*phi y⌋₊ (q-1)
  apply min_le_min_right
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (strict_phi.monotone h) (Nat.cast_nonneg _))

theorem measurable (q : ℕ) (hq : 0<q) : Measurable (bin q hq) :=
  (mono q hq).measurable

theorem interior (q : ℕ) (hq : 0<q) (j : Fin q) {r : ℝ}
    (hlo : (j:ℝ)/q < phi r) (hhi : phi r < ((j:ℝ)+1)/q) : bin q hq r = j := by
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have hr : 0 ≤ phi r := measureReal_nonneg
  have fl : ⌊(q:ℝ)*phi r⌋₊ = j.val := by
    apply (Nat.floor_eq_iff (mul_nonneg qr.le hr)).2
    rw [mul_comm]
    exact ⟨((div_lt_iff₀ qr).1 hlo).le,(lt_div_iff₀ qr).1 hhi⟩
  apply Fin.ext
  change min _ _ = _
  rw [fl,min_eq_left (by have := j.isLt; omega)]

private theorem cumulative (q : ℕ) (hq : 0<q) (k : ℕ) (hk : k≤q) :
    (gaussianReal 0 1).real {x | (bin q hq x).val < k} = (k:ℝ)/q := by
  by_cases zero : k=0
  · subst k
    simp
  by_cases last : k=q
  · subst k
    simp [Nat.ne_of_gt hq]
  have hkq : k<q := by omega
  obtain ⟨a,ha⟩ := exists_cut (by omega : 0<k) hkq
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have eqn : {x | (bin q hq x).val < k} = Iio a := by
    ext x
    change min ⌊(q:ℝ)*phi x⌋₊ (q-1)<k ↔ x<a
    rw [min_lt_iff]
    simp only [show ¬q-1<k by omega, or_false]
    rw [Nat.floor_lt (mul_nonneg qr.le (show 0≤phi x from measureReal_nonneg)),
      mul_comm, ← lt_div_iff₀ qr, ← ha, strict_phi.lt_iff_lt]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [eqn, measureReal_def, measure_congr Iio_ae_eq_Iic]
  exact ha

theorem uniform (q : ℕ) (hq : 0<q) (j : Fin q) :
    (gaussianReal 0 1).real {x | bin q hq x = j} = 1/(q:ℝ) := by
  let pre (k : ℕ) := {x | (bin q hq x).val < k}
  have meas : MeasurableSet (pre j.val) :=
    measurableSet_lt ((measurable_of_countable (f:=Fin.val)).comp (measurable q hq)) measurable_const
  have sub : pre j.val ⊆ pre (j.val+1) := fun _ h => Nat.lt_succ_of_lt h
  have eqn : {x | bin q hq x = j} = pre (j.val+1) \ pre j.val := by
    ext x
    change bin q hq x = j ↔ (bin q hq x).val < j.val+1 ∧ ¬ (bin q hq x).val < j.val
    rw [Fin.ext_iff]
    omega
  rw [eqn, measureReal_sdiff sub meas, show (gaussianReal 0 1).real (pre (j.val+1)) = _ from
    cumulative q hq (j.val+1) j.isLt, show (gaussianReal 0 1).real (pre j.val) = _ from
    cumulative q hq j.val j.isLt.le]
  push_cast
  ring

end
end MostLikelyDelaunay.NormalBins
