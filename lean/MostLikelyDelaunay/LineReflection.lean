-- Supports "Sorting Gaussian means on the line gives a 1/2-approximation and is exact for four sites or symmetric means" in the paper.
import MostLikelyDelaunay.LinePath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

namespace MostLikelyDelaunay.LineReflection

open LineDensity LinePath MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

theorem transformed {n} (d : Vector n) (v : ℝ≥0) (f : ℝ→ℝ) (hf : Measurable f)
    (T : ℝ→ℝ) (hT : ∀ z, (gaussianReal z v).map f=gaussianReal (T z) v)
    (π : Equiv.Perm (Fin n)) :
    orderProbability (T ∘ d) v π =
    (joint d v).real ((fun (x : Vector n) i => f (x i)) ⁻¹' orderEvent π) := by
  have map := Measure.pi_map_pi (μ:=fun i => gaussianReal (d i) v)
    (f:=fun _ => f) (fun _ => hf.aemeasurable)
  simp_rw [hT] at map
  change (Measure.pi (fun i => gaussianReal (T (d i)) v)).real (orderEvent π)=_
  rw [← map]
  unfold Measure.real
  have meas : Measurable (fun (x : Vector n) i => f (x i)) := Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  rw [Measure.map_apply meas (measurable_event π)]
  rfl

theorem translate {n} (d : Vector n) (v : ℝ≥0) (a : ℝ) (π : Equiv.Perm (Fin n)) :
    orderProbability (fun i => d i-a) v π=orderProbability d v π := by
  rw [show (fun i=>d i-a)=(fun z=>z-a) ∘ d from rfl,
    transformed d v _ (measurable_id.sub_const a) _ (fun _ => gaussianReal_map_sub_const _) π]
  congr 1
  ext x
  change StrictMono (fun i => x (π i)-a) ↔ StrictMono (fun i => x (π i))
  exact ⟨fun h i j hij => (sub_lt_sub_iff_right a).mp (h hij),
         fun h i j hij => (sub_lt_sub_iff_right a).mpr (h hij)⟩

theorem reflect {n} (d : Vector n) (v : ℝ≥0) (π : Equiv.Perm (Fin n)) :
    orderProbability (fun i => -d i) v π=orderProbability d v (reverse π) := by
  rw [show (fun i=> -d i)=Neg.neg ∘ d from rfl,
    transformed d v _ measurable_neg _ (fun _ => gaussianReal_map_neg) π]
  congr 1
  ext x
  change StrictMono (fun i => -x (π i)) ↔ StrictMono (fun i : Fin n => x (π i.rev))
  constructor
  · intro h i j hlt
    exact neg_lt_neg_iff.mp (h (Fin.rev_lt_rev.mpr hlt))
  · intro h i j hlt
    have := h (Fin.rev_lt_rev.mpr hlt)
    simpa only [Fin.rev_rev,neg_lt_neg_iff] using this

theorem reverse_twice {n} (π : Equiv.Perm (Fin n)) : reverse (reverse π)=π := by
  apply Equiv.ext
  intro i
  change π (i.rev.rev)=π i
  rw [Fin.rev_rev]

theorem cosine {n} (d : Vector n) {v : ℝ≥0} (_hv : v≠0) (π : Equiv.Perm (Fin n)) (x : Vector n) :
    density (d ∘ π) v x+density ((fun i=> -d i) ∘ π) v x =
    2*factor d x v*Real.cosh (scalar (d ∘ π) x/v) := by
  rw [likelihood,likelihood]
  have eng : energy (fun i=> -d i)=energy d := by simp [energy]
  have fac : factor (fun i=> -d i) x v=factor d x v := by simp [factor,eng]
  have sc : scalar ((fun i=> -d i) ∘ π) x= -scalar (d ∘ π) x := by simp [scalar,neg_mul]
  rw [fac,sc,neg_div,Real.cosh_eq]; ring

theorem path_integral {n} (hn : 2≤n) (d : Vector n) {v : ℝ≥0} (hv : v≠0) (π : Equiv.Perm (Fin n)) :
    probability d v π = ∫ x in cone n, 2*factor d x v*Real.cosh (scalar (d ∘ π) x/v) := by
  rw [probability_eq hn,←reflect,order_integral _ hv,order_integral _ hv,←integral_add
    (integrable _ _).restrict (integrable _ _).restrict]
  exact integral_congr_ae (ae_of_all _ (cosine d hv π))

theorem sym_bound {n} (d x : Vector n) (hd : Monotone d) (hx : Monotone x)
    (h : ∀ i, d i.rev= -d i) (π : Equiv.Perm (Fin n)) :
    |scalar (d ∘ π) x|≤ scalar d x := by
  have h₁ := (hd.monovary hx).sum_comp_perm_mul_le_sum_mul (σ:=π)
  have h₂ := (hd.monovary hx).sum_comp_perm_mul_le_sum_mul (σ:=π.trans Fin.revPerm)
  change _ ≤ scalar d x at h₁ h₂
  change ∑ i,d (π i).rev * x i≤_ at h₂
  simp only [h,neg_mul,Finset.sum_neg_distrib] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

theorem symmetric_centered {n} (hn : 2≤n) (d : Vector n) (hd : Monotone d)
    (h : ∀ i, d i.rev= -d i) {v : ℝ≥0} (hv : v≠0) (π : Equiv.Perm (Fin n)) :
    probability d v π ≤ probability d v (Equiv.refl _) := by
  rw [probability_eq hn,probability_eq hn,←reflect,←reflect,
    order_integral _ hv,order_integral _ hv,order_integral _ hv,order_integral _ hv,
    ←integral_add (integrable _ _).restrict (integrable _ _).restrict,
    ←integral_add (integrable _ _).restrict (integrable _ _).restrict]
  apply setIntegral_mono_on ((integrable _ _).add (integrable _ _)).restrict
    ((integrable _ _).add (integrable _ _)).restrict (measurable_cone _)
  intro x hx
  simp only [Pi.add_apply]
  rw [cosine d hv π,cosine d hv (Equiv.refl _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  exact Real.cosh_le_cosh.mpr (by
    have := sym_bound d x hd (show StrictMono x from hx).monotone h π
    rw [abs_div,abs_div,abs_of_nonneg v.coe_nonneg]
    exact div_le_div_of_nonneg_right (this.trans (le_abs_self _)) v.coe_nonneg)

end MostLikelyDelaunay.LineReflection

end
