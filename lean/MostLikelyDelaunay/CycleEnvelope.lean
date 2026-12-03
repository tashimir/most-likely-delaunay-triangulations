-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.CycleRepair

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.CycleEnvelope

open FieldLaw FieldResponse CellTests Pattern

theorem factor_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : LinearCycle ι) (d : ι) (θ : ℝ) (s : ι → Bool)
    (hp : Function.Injective g.predecessor) (hfix : ∀ q, g.predecessor q ≠ q)
    {G C₀ C t K : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x-LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hκ : ∀ q, |CycleCoefficient.kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q)| ≤ K)
    (hsmall : Real.exp (12*C*Fintype.card ι*Truncation.mean μ t) ≤ 3/2) :
    |normalized μ (withField g d θ) s-1| ≤
      Fintype.card ι*K + (12*C*Fintype.card ι*Truncation.mean μ t)^2*
        Real.exp (12*C*Fintype.card ι*Truncation.mean μ t) + 3*G*|θ| := by
  let g₀ := withField g d 0
  let w q := CycleCoefficient.kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q)
  let term q := signOf (s q)*signOf (s (g.predecessor q))*w q
  let R := (12*C*Fintype.card ι*Truncation.mean μ t)^2*Real.exp (12*C*Fintype.card ι*Truncation.mean μ t)
  have zero (q : ι) : g₀.field q = 0 := by simp [g₀, withField]
  have hz : |normalized μ g₀ s - (1 + ∑ i, term i)| ≤ R :=
    CycleFormula.zero_field_cycle μ hsym g₀ s hp hfix zero hLip hG ht hC hCG hGC hbc
  have sign_abs (z : Bool) : |signOf z| = 1 := by cases z <;> norm_num [signOf]
  have hlead : |∑ q, term q| ≤ Fintype.card ι*K := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, K := Finset.sum_le_sum fun q _ => by simpa [term, abs_mul, sign_abs] using hκ q
      _ = _ := by simp
  have hf := FieldPerturbation.small_field_change μ hsym g s d θ hp hLip hG ht hC hCG hGC hbc hsmall
  change |normalized μ (withField g d θ) s - normalized μ g₀ s| ≤ _ at hf
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hz).1, (abs_le.mp hz).2, (abs_le.mp hf).1,
    (abs_le.mp hf).2, (abs_le.mp hlead).1, (abs_le.mp hlead).2]

end MostLikelyDelaunay.CycleEnvelope
