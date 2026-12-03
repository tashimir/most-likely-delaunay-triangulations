-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.LocalMajorants
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BridgeBudget

open LocalMajorants Truncation

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

noncomputable def leftMean (C t s : ℝ) : ℝ :=
  ∫ r : TwoPairs, bridge C s r * cell C 0 t 0 r.1 ∂(μ.prod μ).prod (μ.prod μ)

noncomputable def rightMean (C t s : ℝ) : ℝ :=
  ∫ r : TwoPairs, bridge C s r * cell C 0 t 0 r.2 ∂(μ.prod μ).prod (μ.prod μ)

noncomputable def bothMean (C t s : ℝ) : ℝ :=
  ∫ r : TwoPairs, bridge C s r * cell C 0 t 0 r.1 * cell C 0 t 0 r.2
    ∂(μ.prod μ).prod (μ.prod μ)

noncomputable def soloMean (C G t θ : ℝ) : ℝ := ∫ r, cell C G t θ r ∂μ.prod μ

noncomputable def edgeAllowance (C t s : ℝ) : ℝ :=
  2 * leftMean μ C t s + 2 * rightMean μ C t s + 4 * bothMean μ C t s

theorem edge_allowance_bound {C t s : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hsmall : 4 * C * mean μ t ≤ 1) :
    edgeAllowance μ C t s ≤ 128 * C^2 * joint μ t s := by
  have ll : leftMean μ C t s ≤ _ := one_bound μ ht hs C
  have rr : rightMean μ C t s ≤ _ := one_right_bound μ ht hs C
  have bb : bothMean μ C t s ≤ _ := two_bound μ ht hs hC
  have hn : 0 ≤ C^2 * joint μ t s := mul_nonneg (sq_nonneg C) (joint_nonneg μ ht hs)
  have hm := mul_le_mul_of_nonneg_left hsmall hn
  unfold edgeAllowance
  nlinarith only [ll, rr, bb, hm]

theorem isolated_allowance_bound {C G t θ : ℝ} (ht : 0 ≤ t) (hG : 0 ≤ G) (hGC : G ≤ C)
    (hθ : |θ| ≤ mean μ t) :
    1 + 2 * soloMean μ C G t θ ≤ 1 + 12 * C * mean μ t := by
  have e : soloMean μ C G t θ ≤ _ := cell_bound μ ht hG hGC hθ
  linarith

private theorem edge_nonneg {C t s : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ edgeAllowance μ C t s := by
  unfold edgeAllowance leftMean rightMean bothMean
  rw [one_exact μ ht hs, one_right_exact μ ht hs, two_exact μ ht hs]
  have ha := mean_nonneg μ ht
  have hb := mean_nonneg μ hs
  have hw := joint_nonneg μ ht hs
  positivity

noncomputable def endpointWeight (C t s : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then 2 * leftMean μ C t s else
  if j = 1 then 2 * rightMean μ C t s else 4 * bothMean μ C t s

theorem grouped_choices_bound (E R : Type*) [Fintype E] [Fintype R] [DecidableEq E] [DecidableEq R]
    {C G t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hG : 0 ≤ G) (hGC : G ≤ C)
    (hsmall : 4 * C * mean μ t ≤ 1) (θ : R → ℝ) (hθ : ∀ i, |θ i| ≤ mean μ t)
    (m : ℕ) (hm : Fintype.card R ≤ m) :
    (∑ σ : E → Fin 3, ∏ e : E, endpointWeight μ C t s (σ e)) *
      (∑ τ : R → Bool, ∏ i : R, if τ i then 2 * soloMean μ C G t (θ i) else 1) ≤
      (128 * C^2 * joint μ t s) ^ Fintype.card E * Real.exp (12 * C * m * mean μ t) := by
  classical
  have hC : 0 ≤ C := hG.trans hGC
  have edgeSum : (∑ j : Fin 3, endpointWeight μ C t s j) = edgeAllowance μ C t s := by
    rw [Fin.sum_univ_three]
    norm_num [endpointWeight, edgeAllowance, add_assoc]
  have soloSum (i : R) : (∑ k : Bool, if k then 2 * soloMean μ C G t (θ i) else 1) =
      1 + 2 * soloMean μ C G t (θ i) := by
    simp [add_comm]
  rw [← Fintype.prod_sum (fun (_ : E) (j : Fin 3) => endpointWeight μ C t s j),
    ← Fintype.prod_sum (fun (i : R) (k : Bool) => if k then 2 * soloMean μ C G t (θ i) else 1)]
  simp only [edgeSum, soloSum, Finset.prod_const, Finset.card_univ]
  have hb (i : R) : 0 ≤ 2 * soloMean μ C G t (θ i) := by
    unfold soloMean
    rw [cell_exact μ ht]
    have ha := mean_nonneg μ ht
    positivity
  have ha := mean_nonneg μ ht
  have eBound := pow_le_pow_left₀ (edge_nonneg μ hC ht hs)
    (edge_allowance_bound μ hC ht hs hsmall) (Fintype.card E)
  have soloBound : (∏ i : R, (1 + 2 * soloMean μ C G t (θ i))) ≤
      Real.exp (12*C*m*mean μ t) := by
    calc
      _ ≤ (1 + 12*C*mean μ t) ^ Fintype.card R := by
        simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset R))
          (f := fun i => 1 + 2 * soloMean μ C G t (θ i)) (g := fun _ => 1 + 12*C*mean μ t)
          (fun i _ => by linarith [hb i]) (fun i _ => isolated_allowance_bound μ ht hG hGC (hθ i))
      _ ≤ (Real.exp (12*C*mean μ t)) ^ Fintype.card R := by
        apply pow_le_pow_left₀ (by positivity)
        simpa [add_comm] using Real.add_one_le_exp (12*C*mean μ t)
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hm' : (Fintype.card R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith only [mul_le_mul_of_nonneg_right hm' (mul_nonneg hC ha)]
  have hw := joint_nonneg μ ht hs
  exact mul_le_mul eBound soloBound (Finset.prod_nonneg fun i _ => by linarith [hb i])
    (pow_nonneg (by positivity) _)

end MostLikelyDelaunay.BridgeBudget
