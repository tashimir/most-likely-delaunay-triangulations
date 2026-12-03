-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.CycleCoefficient
import MostLikelyDelaunay.Reindex

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.CycleFormula

open BlockLaw Pattern Selection CycleCoefficient

theorem sum_by_degree {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) :
    (∑ K, f K) = f ∅ + (∑ q, f {q}) +
      ∑ K ∈ (Finset.univ : Finset ι).powerset with 2 ≤ K.card, f K := by
  classical
  let m (K : Finset ι) := (if K = ∅ then f ∅ else 0) +
    (∑ q : ι, if ({q} : Finset ι) = K then f {q} else 0) +
    (if 2 ≤ K.card then f K else 0)
  have aux (K : Finset ι) : f K = m K := by
    by_cases he : K = ∅
    · subst K; simp [m]
    by_cases h1 : K.card = 1
    · obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp h1
      simp [m]
    have hge : 2 ≤ K.card := by
      have hzero : K.card ≠ 0 := by simpa using he
      omega
    have hn (q : ι) : ({q} : Finset ι) ≠ K := by
      rintro rfl
      simp at h1
    simp [m,he,hn,hge]
  calc
    _ = ∑ K, m K := Finset.sum_congr rfl fun K _ => aux K
    _ = _ := by
      unfold m
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun K q => if ({q} : Finset ι) = K then f {q} else 0)]
      simp [Finset.sum_filter]

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (s : ι → Bool)

private def weight (s : ι → Bool) (K H : Finset ι) : ℝ :=
  (∏ i ∈ K, signOf (s i)) * ∏ i ∈ H, signOf (s i)

private noncomputable def row (K : Finset ι) : ℝ :=
  ∑ H ∈ (Finset.univ \ K).powerset, weight s K H * termMean μ g h K H ∅

omit [Fintype ι] [DecidableEq ι] in
private theorem weight_abs (K H : Finset ι) : |weight s K H| = 1 := by
  have a (i : ι) : |signOf (s i)| = 1 := by cases hs : s i <;> simp [signOf]
  simp [weight, abs_mul, Finset.abs_prod, a]

include hsym in
private theorem empty_row : row μ g h s ∅ = 1 := by
  classical
  unfold row
  rw [Finset.sum_eq_single ∅]
  · simp [weight, termMean, BridgeTerms.term]
  · intro H _ hne
    obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hzero := (Predecessor.cdf_unmatched_main_cancels μ hsym h.left h.right h.a h.b h.c
      g.predecessor g.a g.b g.c g.field ∅ H ∅ hq (by simp) (by simp)).2
    change termMean μ g h ∅ H ∅ = 0 at hzero
    rw [hzero,mul_zero]
  · simp

include hsym in
private theorem one_row (q : ι) (hne : g.predecessor q ≠ q) (hθ : g.field q = 0) :
    row μ g h s {q} = signOf (s q) * signOf (s (g.predecessor q)) *
      kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q) := by
  classical
  let p := g.predecessor q
  unfold row
  rw [Finset.sum_eq_single {p}]
  · simp [weight,p,singleton_term_eq_kappa μ hsym g h q hne hθ]
  · intro H hH hneH
    by_cases h0 : H = ∅
    · subst H
      have hzero := Parity.odd_term_integral_zero μ hsym h.left h.right h.a h.b h.c
        g.predecessor g.a g.b g.c g.field {q} ∅ ∅ (by simpa using hθ) (by simp)
      change termMean μ g h {q} ∅ ∅ = 0 at hzero
      rw [hzero,mul_zero]
    · have hn : ¬ H ⊆ {p} := fun hs => (Finset.subset_singleton_iff.mp hs).elim h0 hneH
      obtain ⟨j,hj,hjp⟩ := Finset.not_subset.mp hn
      have hdis : Disjoint ({q} : Finset ι) H := by
        apply Finset.disjoint_left.mpr
        intro i hi hmem
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH hmem)).2 hi
      have hpred : ∀ i ∈ ({q} : Finset ι), g.predecessor i ≠ j := by
        intro i hi
        obtain rfl := Finset.mem_singleton.mp hi
        exact Ne.symm (by simpa [p] using hjp)
      have hzero := (Predecessor.cdf_unmatched_main_cancels μ hsym h.left h.right h.a h.b h.c
        g.predecessor g.a g.b g.c g.field {q} H ∅ hj hdis hpred).2
      change termMean μ g h {q} H ∅ = 0 at hzero
      rw [hzero,mul_zero]
  · simp [p,hne]

include hsym in

private theorem zero_field_sum (hp : Function.Injective g.predecessor)
    (hfix : ∀ q, g.predecessor q ≠ q) (hzero : ∀ q, g.field q = 0)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ q, |g.b q| ≤ C₀*t ∧ |g.c q| ≤ C₀*t) :
    |(∑ K : Finset ι, ∑ H ∈ (Finset.univ \ K).powerset, weight s K H * termMean μ g h K H ∅) -
       (1 + ∑ q, signOf (s q) * signOf (s (g.predecessor q)) *
          kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q))| ≤
      (12*C*Fintype.card ι*Truncation.mean μ t)^2*Real.exp (12*C*Fintype.card ι*Truncation.mean μ t) := by
  classical
  change |(∑ K, row μ g h s K) - _| ≤ _
  rw [sum_by_degree, empty_row μ hsym g h s]
  simp_rw [one_row μ hsym g h s _ (hfix _) (hzero _)]
  rw [add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (CycleRemainder.cycle_high_order_sum μ hsym g h hp hLip hG ht hC hCG hGC
    Finset.univ (fun q _ => hbc q) (fun q _ => by simpa [hzero q] using Truncation.mean_nonneg μ ht))
  apply Finset.sum_le_sum
  intro K _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro H _
  rw [abs_mul, weight_abs, one_mul]

private def noBridges (ι : Type*) : Bridges ι Empty where
  left := Empty.elim
  right := Empty.elim
  a := Empty.elim
  b := Empty.elim
  c := Empty.elim

private def target (s : ι → Bool) : ι ⊕ Empty → Bool := Sum.elim s Empty.elim

omit [DecidableEq ι] [NullSingletonClass μ] in

private theorem cycle_event (s : ι → Bool) :
    ((sharedLaw μ).prod (privateLaw (β := Empty) μ)).real
      (Pattern.readout g (noBridges ι) ⁻¹' {target s}) =
      (CellTests.cycleNoiseLaw μ ι).real (g.positive ⁻¹' {s}) := by
  let proj := fun r : Shared ι × Private ι Empty => (r.1,r.2.1)
  let ν := Measure.pi fun _ : ι => μ
  let νb := Measure.pi fun _ : Empty => μ.prod μ
  have pp : MeasurePreserving proj ((sharedLaw μ).prod (privateLaw μ)) (CellTests.cycleNoiseLaw μ ι) :=
    (MeasurePreserving.id (sharedLaw μ)).prod (measurePreserving_fst (μ := ν) (ν := νb))
  have event : Pattern.readout g (noBridges ι) ⁻¹' {target s} = proj ⁻¹' (g.positive ⁻¹' {s}) := by
    ext r
    change (Pattern.readout g (noBridges ι) r = target s) ↔ g.positive (proj r) = s
    have hh (q : ι) : Pattern.readout g (noBridges ι) r (Sum.inl q) = g.positive (proj r) q := by
      change (if 0 < level g r.1 q - r.2.1 q then true else false) = _
      rw [level_sub_private]
      rfl
    constructor
    · intro he
      funext q
      exact (hh q).symm.trans (congrFun he (Sum.inl q))
    · intro he
      funext j
      cases j with
      | inl q => exact (hh q).trans (congrFun he q)
      | inr q => exact q.elim
  have hm : MeasurableSet (g.positive ⁻¹' {s}) :=
    (measurable_pi_iff.mpr (g.measurable_positive)) (MeasurableSet.singleton s)
  rw [event, ← map_measureReal_apply pp.measurable hm, pp.map_eq]

include hsym in
omit [DecidableEq ι] in

theorem reversal (hzero : ∀ q, g.field q = 0) :
    (CellTests.cycleNoiseLaw μ ι).real (g.positive ⁻¹' {s}) =
      (CellTests.cycleNoiseLaw μ ι).real (g.positive ⁻¹' {fun q => !(s q)}) := by
  let π := Measure.pi fun _ : ι => μ
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.neg ℝ)
  have hπ : MeasurePreserving e π π :=
    measurePreserving_pi (fun _ : ι => μ) (fun _ : ι => μ) (fun _ => hsym)
  let f := (e.prodCongr e).prodCongr e
  have hf : MeasurePreserving f (CellTests.cycleNoiseLaw μ ι) (CellTests.cycleNoiseLaw μ ι) :=
    (hπ.prod hπ).prod hπ
  let A := g.positive ⁻¹' {s}
  let B := g.positive ⁻¹' {fun q => !(s q)}
  have hB : MeasurableSet B :=
    (measurable_pi_iff.mpr (g.measurable_positive)) (MeasurableSet.singleton _)
  have he : A =ᵐ[CellTests.cycleNoiseLaw μ ι] f ⁻¹' B := by
    have hnt : ∀ᵐ y ∂CellTests.cycleNoiseLaw μ ι, ∀ q, g.value y q ≠ 0 :=
      ae_all_iff.mpr (fun q => g.ae_value_ne_zero μ q)
    filter_upwards [hnt] with y hy
    apply propext
    change (g.positive y = s) ↔ g.positive (f y) = (fun q => !(s q))
    have hflip (q : ι) : g.positive (f y) q = !(g.positive y q) := by
      have hv : g.value (f y) q = -g.value y q := by
        change g.a q*(-(y.1.1 q)) + g.b q*(-(y.1.1 (g.predecessor q))) +
          g.c q*(-(y.1.2 q)) - (-(y.2 q)) + g.field q = -g.value y q
        unfold CellTests.LinearCycle.value
        rw [hzero]
        ring
      unfold CellTests.LinearCycle.positive
      rw [hv]
      rcases lt_or_gt_of_ne (hy q) with h | h <;> simp [h, not_lt.mpr h.le]
    constructor
    · intro h; funext q; rw [hflip, h]
    · intro h; funext q
      have eq := congrFun h q
      simpa [hflip] using congrArg Bool.not eq
  calc
    _ = (CellTests.cycleNoiseLaw μ ι).real (f ⁻¹' B) := measureReal_congr he
    _ = _ := by rw [← map_measureReal_apply hf.measurable hB, hf.map_eq]

include hsym in

theorem zero_field_cycle (hp : Function.Injective g.predecessor)
    (hfix : ∀ q, g.predecessor q ≠ q) (hzero : ∀ q, g.field q = 0)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ q, |g.b q| ≤ C₀*t ∧ |g.c q| ≤ C₀*t) :
    |(2 : ℝ)^Fintype.card ι * (CellTests.cycleNoiseLaw μ ι).real (g.positive ⁻¹' {s}) -
       (1 + ∑ q, signOf (s q) * signOf (s (g.predecessor q)) *
          kappa μ (g.a (g.predecessor q)) (g.a q) (g.b q) (g.c q))| ≤
      (12*C*Fintype.card ι*Truncation.mean μ t)^2*Real.exp (12*C*Fintype.card ι*Truncation.mean μ t) := by
  classical
  have hs := Reindex.sign_expansion μ g (noBridges ι) (target s)
  have he : (Finset.univ : Finset (Finset Empty)) = {∅} := by
    ext X
    exact iff_of_true (Finset.mem_univ X) (Finset.mem_singleton.mpr (Subsingleton.elim _ _))
  simp only [Fintype.card_sum, Fintype.card_empty, Nat.add_zero, he, Finset.sum_singleton,
    cycle_event μ g s] at hs
  rw [hs]
  have hw (K H : Finset ι) (hH : H ∈ (Finset.univ \ K).powerset) :
      Reindex.weight (target s) K H (∅ : Finset Empty) = weight s K H := by
    have dis : Disjoint K H := by
      apply Finset.disjoint_left.mpr
      intro q hk hh
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH hh)).2 hk
    simp [Reindex.weight, weight, target, Finset.prod_union dis]
  have hsum (K : Finset ι) :
      (∑ H ∈ (Finset.univ \ K).powerset, Reindex.weight (target s) K H (∅ : Finset Empty) *
        termMean μ g (noBridges ι) K H ∅) =
      ∑ H ∈ (Finset.univ \ K).powerset, weight s K H * termMean μ g (noBridges ι) K H ∅ :=
    Finset.sum_congr rfl fun H hH => by rw [hw K H hH]
  simp_rw [hsum]
  exact zero_field_sum μ hsym g (noBridges ι) s hp hfix hzero hLip hG ht hC hCG hGC hbc

end MostLikelyDelaunay.CycleFormula
