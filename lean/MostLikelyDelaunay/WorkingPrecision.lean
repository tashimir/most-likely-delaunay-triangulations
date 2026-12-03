-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.CandidateTemplate
import MostLikelyDelaunay.StabilityScale

namespace MostLikelyDelaunay.WorkingPrecision
open Enumerated CandidateTemplate Probability

def bits (cap : ℕ) (τ : ℚ) := cap + Nat.clog 2 (RationalClearance.height τ⁻¹) + 1
theorem lower_tau (cap : ℕ) {τ : ℚ} (hτ : 0<τ) : 1/(2:ℝ)^(bits cap τ)≤τ := by
  have hr : (0:ℝ)<τ:=by exact_mod_cast hτ
  have h:=RationalClearance.magnitude τ⁻¹
  rw [abs_of_pos (inv_pos.mpr hτ)] at h
  have power : RationalClearance.height τ⁻¹≤2^bits cap τ :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by unfold bits;omega))
  have b : ((τ:ℝ))⁻¹ ≤ (2:ℝ)^bits cap τ := by exact_mod_cast h.trans (by exact_mod_cast power)
  exact (div_le_iff₀ (by positivity)).2 (by rw [inv_le_iff_one_le_mul₀ hr] at b;linarith only [b])

theorem min_param {raw : List GridEdgeListProducer.Arc} (A : Template raw) (b : Block cap) (a : Cells A.D) (τ : ℚ) :
    1/(2:ℝ)^(bits cap τ) ≤ ((cell A b a).t:ℝ) := by
  have mult := ((Finset.mem_filter.mp ((listed cap _).1 ((table cap).get_mem b))).1)
  simp only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range] at mult
  have l : j b≤cap := by exact Nat.le_of_lt_succ mult.1
  have k' : k b≤cap := by exact Nat.le_of_lt_succ mult.2.1
  have val (v : ℕ) (hj : v≤cap) : 1/(2:ℝ)^(bits cap τ) ≤ (Enumerated.scale v:ℝ) := by
    rw [cast_scale,DyadicScales.scale,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold bits;omega))
  cases a with
  | inl q => exact val _ l
  | inr e => exact val _ k'

theorem field_size (b : Block cap) : |field b|≤1 := by
  let q:=(table cap).get b
  have cond:=(Finset.mem_filter.mp ((listed cap _).1 ((table cap).get_mem b))).2
  have pos : 0≤field b := by unfold field FieldGrid.field FieldGrid.dyadicStart;positivity
  rw [abs_of_nonneg pos]
  rcases cond.2.2.2 with zero|prior
  · change FieldGrid.field (FieldGrid.dyadicStart (2*q.1+q.2.1)) q.2.2≤1
    rw [zero];simp only [FieldGrid.field,pow_zero,mul_one,FieldGrid.dyadicStart]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · by_cases z : num b=0
    · simp only [field,z,FieldGrid.field,pow_zero,mul_one,FieldGrid.dyadicStart]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · have eq : num b=(num b-1)+1 := by omega
      unfold field
      conv_lhs => arg 2;rw [eq]
      simp only [FieldGrid.field,pow_succ,←mul_assoc]
      change FieldGrid.field _ (num b-1)*(5/4)≤1
      change FieldGrid.field (FieldGrid.dyadicStart (2*j b+k b)) (num b-1)<1/4 at prior
      linarith

theorem radius (s : ℕ) : (2:ℝ)^s+2≤2^(s+2) := by
  rw [pow_add]; have := one_le_pow₀ (n:=s) (by norm_num : (1:ℝ)≤2); linarith

end MostLikelyDelaunay.WorkingPrecision
