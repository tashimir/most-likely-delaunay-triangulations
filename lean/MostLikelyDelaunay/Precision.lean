-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.WorkingPrecision
import MostLikelyDelaunay.GeomTemplate
import MostLikelyDelaunay.StabilityScale

namespace MostLikelyDelaunay.Precision
open GeomTable GeomTemplate Probability
abbrev bits := WorkingPrecision.bits
abbrev lower_tau := WorkingPrecision.lower_tau

theorem min_param {raw : List GridEdgeListProducer.Arc} (A : Template raw) (b : Block cap) (a : Cells A.D) (τ : ℚ) :
    1/(2:ℝ)^(bits cap τ) ≤ ((cell A b a).t:ℝ) := by
  have mult := ((Finset.mem_filter.mp ((Enumerated.listed _ _).1 (GeomTable.original ((table cap).get_mem b)))).1)
  simp only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range] at mult
  have l : j b≤cap := by exact (Nat.le_of_lt_succ mult.1).trans (Nat.unpair_left_le _)
  have k' : k b≤cap := by exact (Nat.le_of_lt_succ mult.2.1).trans (Nat.unpair_left_le _)
  have val (v : ℕ) (hj : v≤cap) : 1/(2:ℝ)^(bits cap τ) ≤ (Enumerated.scale v:ℝ) := by
    rw [Enumerated.cast_scale,DyadicScales.scale,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold bits WorkingPrecision.bits;omega))
  cases a with
  | inl q => exact val _ l
  | inr e => exact val _ k'

theorem field_size (b : Block cap) : |field b|≤1 := by
  let q:=(table cap).get b
  have cond:=(Finset.mem_filter.mp ((Enumerated.listed _ _).1 (GeomTable.original ((table cap).get_mem b)))).2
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

end MostLikelyDelaunay.Precision
