-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LineDensity

noncomputable section

namespace MostLikelyDelaunay.LinePath

open MeasureTheory ProbabilityTheory LineDensity
open scoped BigOperators ENNReal NNReal

def reverse {n} (π : Equiv.Perm (Fin n)) := Fin.revPerm.trans π

def event {n} (π : Equiv.Perm (Fin n)) := orderEvent π ∪ orderEvent (reverse π)

def probability {n} (d : Vector n) (v : ℝ≥0) (π : Equiv.Perm (Fin n)) :=
  (joint d v).real (event π)

theorem disjoint {n} (hn : 2≤n) (π : Equiv.Perm (Fin n)) :
    Disjoint (orderEvent π) (orderEvent (reverse π)) := by
  refine Set.disjoint_left.mpr fun x hx hr => ?_
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have h : i<j := by change (0:ℕ)<1; decide
  exact (not_lt_of_ge (le_of_lt (hx (Fin.rev_lt_rev.mpr h)))) (hr h)

theorem probability_eq {n} (hn : 2≤n) (d : Vector n) (v : ℝ≥0) (π : Equiv.Perm (Fin n)) :
    probability d v π=orderProbability d v π+orderProbability d v (reverse π) := by
  let _ : IsProbabilityMeasure (joint d v) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  exact measureReal_union (disjoint hn π) (measurable_event _)

def scalar {n} (d x : Vector n) := ∑ i, d i*x i
def energy {n} (d : Vector n) := ∑ i,(d i)^2

def factor {n} (d x : Vector n) (v : ℝ≥0) :=
  (Real.sqrt (2*Real.pi*v))⁻¹^n * Real.exp (-(energy x+energy d)/(2*v))

theorem likelihood {n} (d x : Vector n) (v : ℝ≥0) (π : Equiv.Perm (Fin n)) :
    density (d ∘ π) v x = factor d x v * Real.exp (scalar (d ∘ π) x/v) := by
  have sq : ∑ i, (x i-d (π i))^2=energy x+energy d-2*scalar (d ∘ π) x := by
    calc
      _ = ∑ i, ((x i)^2+(d (π i))^2-2*(d (π i)*x i)) := by apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,energy,
            scalar,Function.comp_apply,Equiv.sum_comp π (fun i => d i^2)]
  unfold density gaussianPDFReal factor
  rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_assoc ((Real.sqrt (2*Real.pi*v))⁻¹^n),←Real.exp_add,←Finset.sum_div,Finset.sum_neg_distrib]
  simp only [Function.comp_apply]
  rw [sq]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem oriented_optimal {n} (d : Vector n) (hd : Monotone d) {v : ℝ≥0} (hv : v≠0)
    (π : Equiv.Perm (Fin n)) : orderProbability d v π ≤ orderProbability d v (Equiv.refl _) := by
  rw [order_integral _ hv,order_integral _ hv]
  refine setIntegral_mono_on (integrable _ _).integrableOn (integrable _ _).integrableOn
    (measurable_cone n) ?_
  intro x hx
  rw [likelihood d x v π,likelihood d x v (Equiv.refl _)]
  have mono : Monotone x := (show StrictMono x from hx).monotone
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    ((hd.monovary mono).sum_comp_perm_mul_le_sum_mul (σ:=π)) v.coe_nonneg)

theorem half {n} (hn : 2≤n) (d : Vector n) (hd : Monotone d) {v : ℝ≥0} (hv : v≠0)
    (π : Equiv.Perm (Fin n)) : probability d v π / 2 ≤ probability d v (Equiv.refl _) := by
  rw [probability_eq hn,probability_eq hn]
  have left := oriented_optimal d hd hv π
  have right := oriented_optimal d hd hv (reverse π)
  have pos : 0≤orderProbability d v (reverse (Equiv.refl _)) := ENNReal.toReal_nonneg
  linarith

end MostLikelyDelaunay.LinePath

end
