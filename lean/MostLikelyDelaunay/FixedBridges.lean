-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.Selection
import MostLikelyDelaunay.SubsetTails
import MostLikelyDelaunay.Grouping
import MostLikelyDelaunay.BridgeBudget
import MostLikelyDelaunay.TermFactor
import MostLikelyDelaunay.BudgetIndex

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FixedBridges

open BlockLaw Selection

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (X : Finset β) : ℝ :=
  ∑ K ∈ Finset.univ.powerset, ∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H X|

theorem sum_main_le (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ) (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (K : Finset ι) (X : Finset β) {W : ℝ}
    (hW : ∀ H : Finset ι, |termMean μ g h K H X| ≤ W) :
    (∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H X|) ≤ (2:ℝ)^K.card * W := by
  classical
  let family := (Finset.univ \ K).powerset
  let live := family.filter (fun H => termMean μ g h K H X ≠ 0)
  have hdis (H) (hH : H ∈ family) : Disjoint K H := by
    apply Finset.disjoint_left.mpr
    intro i hi hHi
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH hHi)).2 hi
  have hc := count_nonzero_main_sets μ hsym g h K X live
    (fun H hH => hdis H (Finset.mem_filter.mp hH).1)
    (fun _ hH => (Finset.mem_filter.mp hH).2)
  have w0 := (abs_nonneg _).trans (hW ∅)
  change (∑ H ∈ family, _) ≤ _
  calc
    _ = ∑ H ∈ live, |termMean μ g h K H X| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro H hH hz
      have : termMean μ g h K H X = 0 := by
        simpa [live, hH] using hz
      simp [this]
    _ ≤ ∑ _H ∈ live, W := Finset.sum_le_sum fun H _ => hW H
    _ = (live.card : ℝ) * W := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) w0

theorem uncovered_zero [DecidableEq β] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsym : MeasurePreserving (fun r : ℝ => -r) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (hone : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y)
    (K : Finset ι) (X : Finset β) (hmiss : ¬∀ x ∈ X, h.left x ∈ K ∨ h.right x ∈ K) :
    (∑ H ∈ (Finset.univ \ K).powerset, |termMean μ g h K H X|) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro H hH
  apply abs_eq_zero.mpr
  by_contra hn
  have hdis : Disjoint K H := Finset.disjoint_left.mpr fun _ hi hHi =>
    (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hH hHi)).2 hi
  exact hmiss (nonzero_forces μ hsym g h hone K H X hdis hn).2.1

structure Parameters (μ : Measure ℝ) (g : CellTests.LinearCycle ι) (h : Bridges ι β)
    (C₀ C G t s : ℝ) : Prop where
  symmetry : MeasurePreserving (fun r : ℝ => -r) μ μ
  pred_injective : Function.Injective g.predecessor
  distinct_ends : ∀ x, h.left x ≠ h.right x
  incidence : ∀ i x y, (i = h.left x ∨ i = h.right x) → (i = h.left y ∨ i = h.right y) → x = y
  lipschitz : ∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y| ≤ G*|x-y|
  nonneg_G : 0 ≤ G
  le_C : G ≤ C
  nonneg_t : 0 ≤ t
  nonneg_s : 0 ≤ s
  one_le_C : 1 ≤ C
  coeff_scale : G*C₀ ≤ C
  coeff_cell : ∀ i, |g.b i| ≤ C₀*t ∧ |g.c i| ≤ C₀*t
  coeff_bridge : ∀ x, |h.b x| ≤ C₀*s ∧ |h.c x| ≤ C₀*s
  zero_ends : ∀ x, g.field (h.left x) = 0 ∧ g.field (h.right x) = 0
  field : ∀ i, |g.field i| ≤ Truncation.mean μ t
  small : 4*C*Truncation.mean μ t ≤ 1

private theorem many_tail {J : Type*} (S : Finset J) (massX : Finset J → ℝ) {z A : ℝ}
    (hz : 0 ≤ z) (m : ℕ) (hm : S.card ≤ m)
    (hb : ∀ X ∈ S.powerset, massX X ≤ z^X.card * Real.exp A) :
    (∑ X ∈ S.powerset with 2 ≤ X.card, massX X) ≤
      ((m : ℝ)*z)^2 * Real.exp (m*z + A) := by
  classical
  have hm' : (S.card:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hsz := mul_le_mul_of_nonneg_right hm' hz
  calc
    _ ≤ ∑ X ∈ S.powerset with 2 ≤ X.card, z^X.card * Real.exp A :=
      Finset.sum_le_sum fun X hX => hb X (Finset.mem_filter.mp hX).1
    _ = (∑ X ∈ S.powerset with 2 ≤ X.card, z^X.card) * Real.exp A :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ ((S.card*z)^2 * Real.exp (S.card*z)) * Real.exp A :=
      mul_le_mul_of_nonneg_right (SubsetTails.at_least_two_bound S hz) (Real.exp_pos _).le
    _ ≤ ((m*z)^2 * Real.exp (m*z)) * Real.exp A := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul _ (Real.exp_le_exp.mpr hsz) (Real.exp_pos _).le (sq_nonneg _)
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hz) hsz _
    _ = _ := by rw [Real.exp_add]; ring

theorem fixed_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) {C₀ C G t s : ℝ}
    (P : Parameters μ g h C₀ C G t s) (X : Finset β) (m : ℕ) (hm : Fintype.card ι ≤ m) :
    mass μ g h X ≤ (128*C^2*Truncation.joint μ t s)^X.card *
      Real.exp (12*C*m*Truncation.mean μ t) := by
  classical
  let l := fun x : X => h.left x
  let r := fun x : X => h.right x
  let R := Grouping.remaining l r
  let e : BudgetIndex.Slot (↥X) (↥R) ≃ ι := Equiv.ofBijective
    (SharedCoordinates.slot l r (fun i : R => i.val))
    (Grouping.slot_bijective l r (fun x => P.distinct_ends x.val)
      (fun i x y hx hy => Subtype.ext (P.incidence i x.val y.val hx hy)))
  let family := Finset.univ.powerset.filter (fun K : Finset ι => BudgetIndex.Hits e K)
  have cover (K : Finset ι) : BudgetIndex.Hits e K ↔ ∀ x ∈ X, h.left x ∈ K ∨ h.right x ∈ K :=
    ⟨fun hh x hx => hh ⟨x,hx⟩, fun hh x => hh x.val x.property⟩
  let w := BudgetIndex.bareWeight μ C G t s e (fun i : R => g.field i.val)
  have bound (K : Finset ι) (hh : BudgetIndex.Hits e K) (H : Finset ι) : |termMean μ g h K H X| ≤ w K :=
    TermFactor.abs_termMean_le_product μ P.symmetry g h P.pred_injective P.distinct_ends P.incidence
      P.lipschitz P.nonneg_G P.nonneg_t P.nonneg_s P.one_le_C P.coeff_scale K H X
      (fun i _ => P.coeff_cell i) (fun x _ => P.coeff_bridge x) (fun x _ => P.zero_ends x) ((cover K).1 hh)
  have hRm : Fintype.card (↥R) ≤ m :=
    (Fintype.card_le_of_injective (fun i : R => i.val) Subtype.val_injective).trans hm
  have last := BudgetIndex.fixed_bridges_bound μ P.nonneg_t P.nonneg_s P.nonneg_G P.le_C P.small
    e (fun i : R => g.field i.val) (fun i => P.field i.val) m hRm family
    (fun _ hK => (Finset.mem_filter.mp hK).2)
  calc
    mass μ g h X = ∑ K ∈ family, ∑ H ∈ (Finset.univ \ K).powerset,
        |termMean μ g h K H X| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro K hK hnot
      apply uncovered_zero μ P.symmetry g h P.incidence K X
      intro hh
      exact hnot (Finset.mem_filter.mpr ⟨hK, (cover K).2 hh⟩)
    _ ≤ ∑ K ∈ family, (2:ℝ)^K.card * w K := by
      apply Finset.sum_le_sum
      intro K hK
      exact sum_main_le μ P.symmetry g h K X (bound K (Finset.mem_filter.mp hK).2)
    _ ≤ _ := by simpa only [Fintype.card_coe] using last

theorem many_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) {C₀ C G t s : ℝ}
    (P : Parameters μ g h C₀ C G t s) (S : Finset β) (m : ℕ)
    (hm : Fintype.card ι ≤ m) (hmB : S.card ≤ m) :
    (∑ X ∈ S.powerset with 2 ≤ X.card, mass μ g h X) ≤
      (m*(128*C^2*Truncation.joint μ t s))^2 *
      Real.exp (m*(128*C^2*Truncation.joint μ t s) + 12*C*m*Truncation.mean μ t) := by
  have hw := Truncation.joint_nonneg μ P.nonneg_t P.nonneg_s
  exact many_tail S _ (by positivity) m hmB (fun X _ => fixed_bound μ g h P X m hm)

theorem many_uniform_remainder (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) {C₀ C G t s : ℝ}
    (P : Parameters μ g h C₀ C G t s) (S : Finset β) (m : ℕ)
    (hm : Fintype.card ι ≤ m) (hmB : S.card ≤ m)
    (hst : s ≤ t) (hsize : (m:ℝ)*Truncation.mean μ t ≤ 1) :
    (∑ X ∈ S.powerset with 2 ≤ X.card, mass μ g h X) ≤
      ((128*C^2)^2 * Real.exp (128*C^2 + 12*C)) *
        (m:ℝ)^2 * Truncation.mean μ t * Truncation.joint μ t s := by
  let a := Truncation.mean μ t
  let w := Truncation.joint μ t s
  let c := 128*C^2
  have hw : 0 ≤ w := Truncation.joint_nonneg μ P.nonneg_t P.nonneg_s
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 0 ≤ C := zero_le_one.trans P.one_le_C
  have hwa : w ≤ a := (Truncation.joint_le_mean_right μ P.nonneg_t P.nonneg_s).trans
    (Truncation.mean_mono μ P.nonneg_s P.nonneg_t hst)
  have hmwa := mul_le_mul_of_nonneg_left hwa (Nat.cast_nonneg m)
  have hmW : (m:ℝ)*w ≤ 1 := hmwa.trans hsize
  have hsmall : (m:ℝ)*(c*w) + 12*C*m*a ≤ c+12*C := by
    have h1 := mul_le_mul_of_nonneg_left hmW hc
    have h2 := mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 12*C)
    change 12*C*((m:ℝ)*a) ≤ _ at h2
    linarith only [h1,h2]
  apply (many_bound μ g h P S m hm hmB).trans
  change ((m:ℝ)*(c*w))^2 * Real.exp ((m:ℝ)*(c*w)+12*C*m*a) ≤
    (c^2 * Real.exp (c+12*C)) * (m:ℝ)^2 * a * w
  calc
    _ ≤ ((m:ℝ)*(c*w))^2 * Real.exp (c+12*C) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall) (sq_nonneg _)
    _ = (c^2*Real.exp (c+12*C)) * (m:ℝ)^2 * (w*w) := by ring
    _ ≤ (c^2*Real.exp (c+12*C)) * (m:ℝ)^2 * (a*w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwa hw) (by positivity)
    _ = _ := by ring

end MostLikelyDelaunay.FixedBridges
