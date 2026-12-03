-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.NormalQuantiles
import MostLikelyDelaunay.NormalScale
import MostLikelyDelaunay.TaylorIntegral

namespace MostLikelyDelaunay.NormalSampler
open NormalQuantiles NormalScale TaylorIntegral NormalCDF
open TaylorBounds (degree)

def evaluator (q : ℕ) : ℚ→ℚ := approxPhi (integralQ (degree (normBound q))) (normBound q)
def result (q j : ℕ) := representative (evaluator q) q j
def abscissa (q j : ℕ) : ℚ := (result q j).point.value

theorem evaluator_error {q : ℕ} (hq : 0<q) (x : ℚ) (hx : |(x:ℝ)|≤cutoff q) :
    |(evaluator q x:ℝ)-phi x|≤1/(16*(q:ℝ)) := by
  have bound : q≤2^(normBound q) :=
    (Nat.lt_size_self q).le.trans (Nat.pow_le_pow_right (by decide) (by unfold normBound;omega))
  apply accurate hq
  · intro r hr
    rw [abs_sub_comm]
    simpa only [area,neg_div] using integralQ_error (normBound q) q
      (by unfold normBound;omega) hq bound r hr
  · exact hx.trans (by apply Nat.cast_le.mpr;unfold cutoff normBound;omega)

theorem in_bin {q : ℕ} (hq : 2≤q) (j : Fin q) :
    (j:ℝ)/q < phi (abscissa q j) ∧ phi (abscissa q j) < ((j:ℝ)+1)/q :=
  interior hq j (evaluator q) (evaluator_error (by omega))

theorem cost (q j : ℕ) :
    (result q j).queries≤2*q.size+6 ∧ (result q j).point.num.natAbs.size≤3*q.size+8 ∧
    (2^(result q j).point.level:ℕ).size≤2*q.size+7 :=
  word_bounds q j (evaluator q)

end MostLikelyDelaunay.NormalSampler
