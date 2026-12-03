-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.TermDomination
import MostLikelyDelaunay.SubsetTails

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.CycleRemainder

open BlockLaw LocalMajorants SharedCoordinates Truncation

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (hp : Function.Injective g.predecessor) {G C₀ C t : ℝ}
    (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)

include hsym hp hLip hG ht hC hCG hGC in

theorem no_bridge_term_bound (K H : Finset ι)
    (hbc : ∀ i ∈ K, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hθ : ∀ i ∈ K, |g.field i| ≤ mean μ t) :
    |Selection.termMean μ g h K H ∅| ≤ (6*C*mean μ t)^K.card := by
  let f := fun i => cell C G t (g.field i)
  let prodF := fun (w : ι → Pair) => ∏ i ∈ K, f i (w i)
  have hm : Measurable prodF :=
    K.measurable_fun_prod (fun i _ => (measurable_cell _ _ _ _).comp (measurable_pi_apply i))
  have push := pairs_preserve μ g.predecessor hp
  have hbound := TermDomination.abs_termMean_le_integral μ hsym g h hLip hG ht
    (le_refl (0:ℝ)) hC hCG K H ∅ hbc (by simp)
  have hprod : (∫ z, prodF (pairs g.predecessor z) ∂sharedLaw μ) =
      ∫ w, prodF w ∂Measure.pi (fun _ : ι => μ.prod μ) := by
    rw [← push.map_eq, integral_map push.measurable.aemeasurable hm.aestronglyMeasurable]
  have hint (i : ι) : 0 ≤ ∫ r, f i r ∂μ.prod μ := by
    rw [show f i = cell C G t (g.field i) from rfl, cell_exact μ ht]
    have hA := mean_nonneg μ ht
    have hC0 : 0 ≤ C := (by linarith)
    positivity
  calc
    _ ≤ ∫ z, prodF (pairs g.predecessor z) ∂sharedLaw μ := by
      simpa only [TermDomination.envelope, Finset.prod_empty, mul_one, prodF, f] using hbound
    _ = _ := hprod
    _ = ∏ i ∈ K, ∫ r, f i r ∂μ.prod μ :=
      Fiber.private_integral_eq_prod (fun _ : ι => μ.prod μ) K f
    _ ≤ ∏ _i ∈ K, (6*C*mean μ t) := Finset.prod_le_prod₀ (fun i _ => hint i)
        (fun i hi => cell_bound μ ht hG hGC (hθ i hi))
    _ = _ := by simp

include hsym hp hLip hG ht hC hCG hGC in

theorem cycle_high_order_sum (U : Finset ι) (hbc : ∀ i ∈ U, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hθ : ∀ i ∈ U, |g.field i| ≤ mean μ t) :
    (∑ K ∈ U.powerset with 2 ≤ K.card, ∑ H ∈ (U \ K).powerset, |Selection.termMean μ g h K H ∅|) ≤
      (12*C*U.card*mean μ t)^2*Real.exp (12*C*U.card*mean μ t) := by
  classical
  let a := 6*C*mean μ t
  have hA := mean_nonneg μ ht
  have hC0 : 0 ≤ C := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have col (K : Finset ι) (hK : K ⊆ U) :
      (∑ H ∈ (U \ K).powerset, |Selection.termMean μ g h K H ∅|) ≤ (2*a)^K.card := by
    let S := (U \ K).powerset
    let J := S.filter fun H => Selection.termMean μ g h K H ∅ ≠ 0
    have cardJ : J.card ≤ 2^K.card :=
      Selection.count_nonzero_main_sets μ hsym g h K ∅ J
        (fun H hH => by
          apply Finset.disjoint_left.mpr
          intro q hq hq'
          have hs := (Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1) hq'
          exact (Finset.mem_sdiff.mp hs).2 hq)
        (fun H hH => (Finset.mem_filter.mp hH).2)
    have hs : (∑ H ∈ S, |Selection.termMean μ g h K H ∅|) =
        ∑ H ∈ J, |Selection.termMean μ g h K H ∅| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro H hS hN
      simp only [Finset.mem_filter, hS, true_and, not_not] at hN
      simp [hN]
    calc
      _ = _ := hs
      _ ≤ ∑ _H ∈ J, a^K.card := by
        apply Finset.sum_le_sum
        intro H _
        apply no_bridge_term_bound μ hsym g h hp hLip hG ht hC hCG hGC K H
        · exact fun i hi => hbc i (hK hi)
        · exact fun i hi => hθ i (hK hi)
      _ = (J.card : ℝ)*a^K.card := by simp
      _ ≤ (2:ℝ)^K.card*a^K.card := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha _)
        exact_mod_cast cardJ
      _ = _ := (mul_pow ..).symm
  calc
    _ ≤ ∑ K ∈ U.powerset with 2 ≤ K.card, (2*a)^K.card :=
      Finset.sum_le_sum (fun K hK => col K (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1))
    _ ≤ _ := SubsetTails.at_least_two_bound U (mul_nonneg (by norm_num) ha)
    _ = _ := by rw [show (U.card:ℝ)*(2*a) = 12*C*U.card*mean μ t by dsimp [a]; ring]

end MostLikelyDelaunay.CycleRemainder
