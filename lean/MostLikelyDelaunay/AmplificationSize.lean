-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.Amplification

namespace MostLikelyDelaunay.AmplificationSize

theorem decaying_factor {ε : ℝ} (hε : 0<ε) (hε' : ε<1) (a : ℕ) :
    ∃ k : ℕ, 1≤k ∧ ∀ {N n : ℕ}, 1≤N → n≤N^(k+a) →
      (2:ℝ)^(-(N:ℝ)^k) ≤ (2:ℝ)^(-(n:ℝ)^(1-ε)) := by
  let k := ⌈(a:ℝ)*(1-ε)/ε⌉₊+1
  refine ⟨k,by dsimp [k]; omega,?_⟩
  intro N n hN hn
  have ceil : (a:ℝ)*(1-ε)/ε≤(k:ℝ) := by
    have h := Nat.le_ceil ((a:ℝ)*(1-ε)/ε)
    dsimp [k]; push_cast; linarith
  have ex : ((k:ℝ)+a)*(1-ε)≤k := by
    have h := (div_le_iff₀ hε).1 ceil
    linarith only [h]
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have size : (n:ℝ)≤(N:ℝ)^(k+a) := by exact_mod_cast hn
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply neg_le_neg
  calc
    _ ≤ ((N:ℝ)^(k+a))^(1-ε) := Real.rpow_le_rpow (by positivity) size (by linarith)
    _ = (N:ℝ)^(((k:ℝ)+a)*(1-ε)) := by rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]; push_cast; rfl
    _ ≤ (N:ℝ)^(k:ℝ) := Real.rpow_le_rpow_of_exponent_le hN' ex
    _ = _ := Real.rpow_natCast ..

theorem dyadic_log (h : ℕ) : Real.log (1/(1/(2:ℝ)^h)) + 4 ≤ (h:ℝ)+4 := by
  have hh : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [one_div,inv_inv,Real.log_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(h:ℝ) by positivity)]

end MostLikelyDelaunay.AmplificationSize
