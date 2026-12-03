-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.FieldLaw
import MostLikelyDelaunay.FieldResponse
import MostLikelyDelaunay.Marginal
import MostLikelyDelaunay.CycleRemainder

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FieldPerturbation

open CellTests BlockLaw LocalMeans FieldLaw FieldResponse Truncation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def emptyBridges (ι : Type*) : Bridges ι Empty :=
  ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

omit [DecidableEq ι] in
private theorem marginal_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : LinearCycle ι) (s : ι → Bool) :
    Marginal.cycleProbability μ g (emptyBridges ι) (Sum.elim s Empty.elim) =
      (cycleNoiseLaw μ ι).real (g.positive ⁻¹' {s}) := by
  let proj := fun x : Shared ι × Private ι Empty => (x.1, x.2.1)
  let π := Measure.pi fun _ : ι => μ
  let ν := Measure.pi fun _ : Empty => μ.prod μ
  have hp : MeasurePreserving proj ((sharedLaw μ).prod (privateLaw μ)) (cycleNoiseLaw μ ι) :=
    (MeasurePreserving.id (sharedLaw μ)).prod (measurePreserving_fst (μ := π) (ν := ν))
  have eq (x : Shared ι × Private ι Empty) :
      (fun i => Pattern.readout g (emptyBridges ι) x (.inl i)) = g.positive (proj x) := by
    funext i
    change (if 0 < level g x.1 i - x.2.1 i then true else false) = _
    rw [level_sub_private]
    rfl
  have hm := (measurable_pi_iff.mpr g.measurable_positive) (MeasurableSet.singleton s)
  rw [← hp.map_eq, map_measureReal_apply hp.measurable hm]
  unfold Marginal.cycleProbability
  congr 1
  ext x
  change ((fun i => Pattern.readout g (emptyBridges ι) x (.inl i)) = s) ↔ g.positive (proj x) = s
  rw [eq]

theorem normalized_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (g : LinearCycle ι) (s : ι → Bool) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hθ : ∀ i, |g.field i| ≤ mean μ t) :
    normalized μ g s ≤ Real.exp (12*C*Fintype.card ι*mean μ t) := by
  classical
  let h := emptyBridges ι
  let σ : ι ⊕ Empty → Bool := Sum.elim s Empty.elim
  let z := 12*C*mean μ t
  have hpos : 0 ≤ z := mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hC)) (mean_nonneg μ ht)
  have e := Marginal.empty_sector_eq_cycle_probability μ g h σ
  rw [marginal_eq] at e
  change _ = normalized μ g s at e
  rw [← e]
  calc
    _ ≤ ∑ K : Finset ι, ∑ H ∈ (Finset.univ \ K).powerset, |Selection.termMean μ g h K H (∅:Finset Empty)| := by
      apply Finset.sum_le_sum
      intro K _
      apply Finset.sum_le_sum
      intro H _
      apply (le_abs_self _).trans
      rw [abs_mul, Reindex.abs_weight, one_mul]
    _ ≤ ∑ K : Finset ι, z^K.card := by
      apply Finset.sum_le_sum
      intro K _
      have h₁ (H : Finset ι) := CycleRemainder.no_bridge_term_bound μ hsym g h hp hLip hG ht hC hCG hGC K H
        (fun i _ => hbc i) (fun i _ => hθ i)
      have u := FixedBridges.sum_main_le μ hsym g h K ∅ h₁
      convert u using 1; rw [← mul_pow]; congr 1; dsimp [z]; ring
    _ = (1+z)^Fintype.card ι := by
      have hh := Finset.prod_one_add (f := fun _ : ι => z) Finset.univ
      simpa using hh.symm
    _ ≤ (Real.exp z)^Fintype.card ι := pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp z]) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [z]; ring

private def outside (d : ι) := (Finset.univ : Finset ι).erase d

private theorem outside_product (μ : Measure ℝ) (g : LinearCycle ι) (s : ι → Bool) (d : ι) (z : Shared ι) :
    (∏ i, factor μ g s i z) = (∏ i ∈ outside d, factor μ g s i z) * factor μ g s d z :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ d)).symm

private theorem outside_upper_of_patterns (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : LinearCycle ι) (s : ι → Bool) (d : ι) {L : ℝ} (hL : ∀ u, normalized μ g u ≤ L) :
    (∫ z, ∏ i ∈ outside d, factor μ g s i z ∂sharedLaw μ) ≤ L := by
  let s' := Function.update s d (!(s d))
  let V := fun z => ∏ i ∈ outside d, factor μ g s i z
  have split (z : Shared ι) : 2 * V z = (∏ i, factor μ g s i z) + ∏ i, factor μ g s' i z := by
    rw [outside_product μ g s d, outside_product μ g s' d]
    have ho : (∏ i ∈ outside d, factor μ g s' i z) = V z := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [factor,s',Function.update_of_ne (Finset.mem_erase.mp hi).1]
    change _ = V z * _ + _
    rw [ho, ← mul_add]
    have hh : factor μ g s d z + factor μ g s' d z = 2 := by
      cases e : s d <;> simp [factor, Pattern.signOf,s', e] <;> ring
    rw [hh,mul_comm]
  have eq := integral_congr_ae (μ := sharedLaw μ) (Filter.Eventually.of_forall split)
  rw [integral_const_mul, integral_add (integrable_factors μ g s Finset.univ)
    (integrable_factors μ g s' Finset.univ), ← normalized_eq_integral, ← normalized_eq_integral] at eq
  change (∫ z, V z ∂sharedLaw μ) ≤ _
  linarith only [eq, hL s, hL s']

theorem field_change (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : LinearCycle ι) (s : ι → Bool)
    (d : ι) (θ θ' : ℝ) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t) :
    |normalized μ (withField g d θ) s - normalized μ (withField g d θ') s| ≤
      2*G*|θ-θ'| * Real.exp (12*C*Fintype.card ι*mean μ t) := by
  let g₀ := withField g d 0
  let V := fun z => ∏ i ∈ outside d, factor μ g₀ s i z
  let k := 2*G*|θ-θ'|
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (by norm_num) hG) (abs_nonneg _)
  have hV z : 0 ≤ V z := Finset.prod_nonneg (fun i _ => factor_nonneg μ g₀ s i z)
  have FV (z) (a : ℝ) : (∏ i, factor μ (withField g d a) s i z) =
      V z * factor μ (withField g d a) s d z := by
    rw [outside_product μ (withField g d a) s d]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [factor,level,g₀,withField,(Finset.mem_erase.mp hi).1]
  have hd (z) : |factor μ (withField g d θ) s d z - factor μ (withField g d θ') s d z| ≤ k := by
    let b := base g d z
    have hx := hLip (b+θ) (b+θ')
    rw [show b+θ-(b+θ')=θ-θ' by ring] at hx
    have hlevel (a : ℝ) : level (withField g d a) z d = b+a := by simp [level,withField,b,base]
    unfold factor
    simp_rw [hlevel]
    rw [show ∀ x y u : ℝ, 1+u*(2*x-1)-(1+u*(2*y-1)) = 2*u*(x-y) by intros; ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hs : |Pattern.signOf (s d)| = 1 := by cases h : s d <;> norm_num [Pattern.signOf]
    rw [hs,mul_one]
    dsimp [k]
    linarith only [hx]
  let p := fun a (z : Shared ι) => ∏ i, factor μ (withField g d a) s i z
  have hip (a : ℝ) : Integrable (p a) (sharedLaw μ) := integrable_factors μ (withField g d a) s Finset.univ
  have hbound : (∫ z, V z ∂sharedLaw μ) ≤ Real.exp (12*C*Fintype.card ι*mean μ t) := by
    apply outside_upper_of_patterns μ g₀ s d
    intro u
    exact normalized_upper μ hsym g₀ u hp hLip hG ht hC hCG hGC hbc
      (fun i => by simpa [g₀,withField] using mean_nonneg μ ht)
  rw [normalized_eq_integral, normalized_eq_integral]
  change |(∫ z, p θ z ∂sharedLaw μ) - ∫ z, p θ' z ∂sharedLaw μ| ≤ _
  rw [← integral_sub (hip θ) (hip θ')]
  calc
    _ ≤ ∫ z, |p θ z - p θ' z| ∂sharedLaw μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := sharedLaw μ) (fun z => p θ z-p θ' z)
    _ ≤ ∫ z, k*V z ∂sharedLaw μ := by
      apply integral_mono ((hip θ).sub (hip θ')).abs ((integrable_factors μ g₀ s (outside d)).const_mul k)
      intro z
      change |p θ z - p θ' z| ≤ k * V z
      simp only [p,FV,← mul_sub,abs_mul,abs_of_nonneg (hV z)]
      rw [mul_comm k]
      exact mul_le_mul_of_nonneg_left (hd z) (hV z)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hbound hk

theorem small_field_change (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (g : LinearCycle ι) (s : ι → Bool)
    (d : ι) (θ : ℝ) (hp : Function.Injective g.predecessor)
    {G C₀ C t : ℝ} (hLip : ∀ x y, |cdf μ x - cdf μ y| ≤ G*|x-y|)
    (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCG : G*C₀ ≤ C) (hGC : G ≤ C)
    (hbc : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t)
    (hsmall : Real.exp (12*C*Fintype.card ι*mean μ t) ≤ 3/2) :
    |normalized μ (withField g d θ) s - normalized μ (withField g d 0) s| ≤ 3*G*|θ| := by
  have h := field_change μ hsym g s d θ 0 hp hLip hG ht hC hCG hGC hbc
  rw [sub_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hsmall (mul_nonneg (mul_nonneg (by norm_num) hG) (abs_nonneg θ))).trans_eq ?_)
  ring

end MostLikelyDelaunay.FieldPerturbation
