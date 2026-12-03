-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.StabilityScale
import MostLikelyDelaunay.LogConfinement

namespace MostLikelyDelaunay.StabilityTuning
open MeasureTheory StabilityPrecision CompletionBudget

private theorem cast_frac (q : ℚ) (pos : 0<q) : (q:ℝ)=(q.num.natAbs:ℝ)/q.den := by
  have num : 0≤q.num := (Rat.num_pos.mpr pos).le
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast num : 0≤(q.num:ℝ))]
  exact_mod_cast q.num_div_den.symm

def index (C : ℕ) (γ β : ℚ) (n : ℕ) :=
  GeometricPrecision.radiusIndex C 1 γ.num.natAbs γ.den β.num.natAbs β.den n

theorem index_spec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (size : Ω→ℝ)
    (C : ℕ) {γ β : ℚ} (g : 0<γ) (b : 0<β) (n : ℕ) (hn : 0<n)
    (tail : ∀ j : ℕ,1≤j → μ.real {x | (2:ℝ)^j<size x}≤C/(j:ℝ)^(γ:ℝ)) :
    let r:=index C γ β n
    1≤r ∧ 256*(n:ℝ)*μ.real {x | (2:ℝ)^r<size x}≤(β:ℝ) ∧
      (r:ℝ)≤1+(256*C*n/(β:ℝ))^((γ:ℝ)⁻¹) := by
  have posnum (q : ℚ) (p : 0<q) : 0<q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr p).ne'
  have e:=GeometricPrecision.radiusIndex_correct C 1 γ.num.natAbs γ.den β.num.natAbs β.den n
    (by decide) (posnum _ g) γ.pos (posnum _ b) β.pos hn
  rw [←cast_frac γ g,←cast_frac β b] at e
  simp only [Nat.cast_one,div_one] at e
  dsimp only [index]
  rw [e]
  exact GeometricPrecision.confinement μ size (Nat.cast_nonneg C) (by exact_mod_cast g) (by exact_mod_cast b) n hn tail

private theorem reciprocal_bits (q : ℚ) (positive : 0<q) :
    1/(2:ℝ)^qbits q≤(q:ℝ) := by
  have h : q.den≤2^(qbits q) := (le_max_right q.num.natAbs q.den).trans (qbits_bound _)
  rw [cast_frac q positive]
  have den : 0<(q.den:ℝ) := by exact_mod_cast q.pos
  calc
    _ ≤ 1/(q.den:ℝ) := one_div_le_one_div_of_le den (by exact_mod_cast h)
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast (Int.natAbs_pos.mpr (Rat.num_pos.mpr positive).ne')) den.le

def sigma (B s cap : ℕ) (τ : ℚ) : ℚ := dyadic B (s+2) (cap+qbits τ)

theorem budgets (B s cap : ℕ) (τ : ℚ) (ht : 0<τ) {t : ℝ} (par : 1/(2:ℝ)^cap≤t) :
    let R:ℝ:=2^s
    let σ:ℝ:=sigma B s cap τ
    0<σ ∧ σ*(R+2)≤1 ∧ ((2:ℝ)^(certBits B))^2*(σ*(R+2))<1 ∧
    320*σ*(R+2)^2≤(τ:ℝ) ∧ 2*(σ*(R+2))≤1/800 ∧ 2*(σ*(R+2))≤t/800 := by
  apply all_budgets (by positivity)
  · rw [pow_add];norm_num;have h : 1≤(2:ℝ)^s := one_le_pow₀ (by norm_num);linarith
  · exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_add_left ..))).trans (reciprocal_bits τ ht)
  · exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_add_right ..))).trans par

end MostLikelyDelaunay.StabilityTuning
