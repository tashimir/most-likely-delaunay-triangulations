-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LinePath
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section

namespace MostLikelyDelaunay.SortingStrict

open MeasureTheory ProbabilityTheory LineDensity LinePath
open scoped BigOperators ENNReal NNReal

variable {n : ℕ}

theorem cone_open (n : ℕ) : IsOpen (cone n) := by
  have h : cone n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i<j), {x : Vector n | x i<x j} := by
    ext x; simp only [cone, Set.mem_iInter]; rfl
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)

theorem cone_nonempty (n : ℕ) : (cone n).Nonempty :=
  ⟨fun i => (i : ℝ), fun a b h => by simpa using h⟩

theorem cone_volume (n : ℕ) : volume (cone n) ≠ 0 :=
  (cone_open n).measure_ne_zero volume (cone_nonempty n)

theorem scalar_swap (d x : Vector n) (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    scalar (d ∘ ⇑(π * Equiv.swap i j)) x - scalar (d ∘ π) x = (d (π i) - d (π j)) * (x j - x i) := by
  unfold scalar
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_add i j hij]
  · simp [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  · intro k _ hk; simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
  · simp
  · simp

theorem swap_strict (d : Vector n) {v : ℝ≥0} (hv : v ≠ 0) (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (inv : d (π j) < d (π i)) :
    orderProbability d v π < orderProbability d v (π * Equiv.swap i j) := by
  rw [order_integral _ hv, order_integral _ hv, ← sub_pos,
    ← integral_sub (integrable _ _).integrableOn (integrable _ _).integrableOn]
  have vpos : (0:ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have gap : ∀ x ∈ cone n, 0 < density (d ∘ ⇑(π * Equiv.swap i j)) v x - density (d ∘ π) v x := by
    intro x hx
    rw [likelihood, likelihood, ← mul_sub]
    apply mul_pos (by unfold factor; positivity)
    rw [sub_pos, Real.exp_lt_exp]
    apply div_lt_div_of_pos_right _ vpos
    have e := scalar_swap d x π hij.ne
    have hx' : x i < x j := hx hij
    nlinarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' (measurable_cone n)).mpr (ae_of_all _ fun x hx => (gap x hx).le))
    ((integrable _ _).sub (integrable _ _)).integrableOn]
  have sub : cone n ⊆ Function.support
      (fun x => density (d ∘ ⇑(π * Equiv.swap i j)) v x - density (d ∘ π) v x) :=
    fun x hx => (gap x hx).ne'
  rw [Set.inter_eq_right.mpr sub]
  exact pos_iff_ne_zero.mpr (cone_volume n)

theorem adjacent_strict {m : ℕ} (d : Vector (m+1)) {v : ℝ≥0} (hv : v ≠ 0) (π : Equiv.Perm (Fin (m+1)))
    (i : Fin m) (inv : d (π i.succ) < d (π i.castSucc)) :
    orderProbability d v π < orderProbability d v (π * Equiv.swap i.castSucc i.succ) :=
  swap_strict d hv π Fin.castSucc_lt_succ inv

theorem reindex (d : Vector n) {v : ℝ≥0} (hv : v ≠ 0) (π σ : Equiv.Perm (Fin n)) :
    orderProbability (d ∘ π) v σ = orderProbability d v (π * σ) := by
  rw [order_integral _ hv, order_integral _ hv]; rfl

theorem sorted_mode (d : Vector n) {v : ℝ≥0} (hv : v ≠ 0) {π : Equiv.Perm (Fin n)}
    (hπ : Monotone (d ∘ π)) (σ : Equiv.Perm (Fin n)) :
    orderProbability d v σ ≤ orderProbability d v π := by
  have h := oriented_optimal (d ∘ π) hπ hv (π⁻¹ * σ)
  have one : π * Equiv.refl _ = π := mul_one π
  rwa [reindex d hv, reindex d hv, mul_inv_cancel_left, one] at h

theorem mode_sorted (d : Vector n) (hd : Function.Injective d) {v : ℝ≥0} (hv : v ≠ 0)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ σ, orderProbability d v σ ≤ orderProbability d v π) :
    StrictMono (d ∘ π) := by
  cases n with
  | zero => exact fun a => a.elim0
  | succ m =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    by_contra h
    have lt : d (π i.succ) < d (π i.castSucc) :=
      lt_of_le_of_ne (not_lt.mp h) fun e => (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne (π.injective (hd e)).symm
    exact (adjacent_strict d hv π i lt).not_ge (hπ _)

theorem mode_iff (d : Vector n) (hd : Function.Injective d) {v : ℝ≥0} (hv : v ≠ 0)
    (π : Equiv.Perm (Fin n)) :
    (∀ σ, orderProbability d v σ ≤ orderProbability d v π) ↔ π = Tuple.sort d := by
  rw [Tuple.eq_sort_iff]
  constructor
  · intro h
    refine ⟨(mode_sorted d hd hv h).monotone, fun i j hij e => ?_⟩
    exact absurd (π.injective (hd e)) hij.ne
  · exact fun h => sorted_mode d hv h.1

theorem unique_mode (d : Vector n) (hd : Function.Injective d) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃! π : Equiv.Perm (Fin n), ∀ σ, orderProbability d v σ ≤ orderProbability d v π :=
  ⟨Tuple.sort d, (mode_iff d hd hv _).mpr rfl, fun π h => (mode_iff d hd hv π).mp h⟩

theorem strict_optimal (d : Vector n) (hd : Function.Injective d) {v : ℝ≥0} (hv : v ≠ 0)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ Tuple.sort d) :
    orderProbability d v σ < orderProbability d v (Tuple.sort d) := by
  have h := mt (mode_iff d hd hv σ).mp hσ
  push Not at h
  obtain ⟨τ, hτ⟩ := h
  exact hτ.trans_le (sorted_mode d hv (Tuple.monotone_sort d) τ)

end MostLikelyDelaunay.SortingStrict

end
