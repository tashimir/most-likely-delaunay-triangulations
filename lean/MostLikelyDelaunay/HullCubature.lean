-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.TaylorIntegral
import Mathlib.MeasureTheory.Integral.Pi

namespace MostLikelyDelaunay.HullCubature

open MeasureTheory Set TaylorBounds
open scoped Interval

abbrev Exponents := Fin 4 → ℕ

abbrev Term := Exponents × ℚ

noncomputable def coordinate : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable def box : Measure (Fin 4 → ℝ) := Measure.pi (fun _=>coordinate)

noncomputable def monomial (t : Term) (x : Fin 4→ℝ) : ℝ :=
  t.2 * ∏ i, (x i)^(t.1 i)

def moment (t : Term) : ℚ := t.2 * ∏ i, (1:ℚ)/((t.1 i:ℚ)+1)

def moments (ts : List Term) : ℚ := (ts.map moment).sum

noncomputable def evaluate (ts : List Term) (x : Fin 4→ℝ) : ℝ := (ts.map (monomial · x)).sum

private theorem coordinate_probability : IsProbabilityMeasure coordinate := by
  constructor
  simp [coordinate,Real.volume_Icc]

private theorem int_power (n : ℕ) : (∫ x,x^n ∂coordinate) = 1/((n:ℝ)+1) := by
  change (∫ x in Icc (0:ℝ) 1, x^n) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), integral_pow]
  simp

private theorem monomial_integrable (t : Term) : Integrable (monomial t) box := by
  apply Integrable.const_mul
  let : IsProbabilityMeasure coordinate := coordinate_probability
  exact Integrable.fintype_prod (fun i=>show IntegrableOn (fun x : ℝ=>x^(t.1 i)) (Icc 0 1) volume from
    (continuous_id.pow _).continuousOn.integrableOn_compact isCompact_Icc)

private theorem int_monomial (t : Term) : (∫ x,monomial t x ∂box)=(moment t:ℝ) := by
  let : IsProbabilityMeasure coordinate := coordinate_probability
  unfold monomial box moment
  rw [integral_const_mul,integral_fintype_prod_eq_prod (fun (i : Fin 4) (x:ℝ) => x^(t.1 i))]; simp [int_power]

theorem integral_exact (ts : List Term) : (∫ x,evaluate ts x ∂box)=(moments ts:ℝ) := by
  have hi (l : List Term) : Integrable (evaluate l) box := by
    induction l with
    | nil => exact (integrable_zero (μ:=box) (ε':=ℝ))
    | cons t l ih => exact (monomial_integrable t).add ih
  induction ts with
  | nil => simp [evaluate,moments]
  | cons t l ih =>
    change (∫ x, monomial t x+evaluate l x ∂box) = _
    rw [integral_add (monomial_integrable t) (hi l),int_monomial,ih]; simp [moments]

theorem integrated_error (K q : ℕ) (hq : q≤K) {g Q : (Fin 4→ℝ) → ℝ}
    (hQ : ∀ᵐ x ∂box, Q x∈Icc 0 ((K:ℝ)^2/2)) (hg : ∀ᵐ x ∂box, |g x|≤K)
    (h1 : Integrable (fun x=>g x*Real.exp (-(Q x))) box)
    (h2 : Integrable (fun x=>g x*partialExp (degree K) (-(Q x))) box) :
    |(∫ x,g x*Real.exp (-(Q x)) ∂box) -
     ∫ x,g x*partialExp (degree K) (-(Q x)) ∂box| ≤ 1/(2:ℝ)^q := by
  let : IsProbabilityMeasure coordinate := coordinate_probability
  let : IsProbabilityMeasure box := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin 4=>coordinate)))
  rw [←integral_sub h1 h2]
  apply le_trans abs_integral_le_integral_abs
  calc
    _ ≤ ∫ _x : Fin 4→ℝ, 1/(2:ℝ)^q ∂box := by
      apply integral_mono_ae ((h1.sub h2).abs) (integrable_const _)
      filter_upwards [hQ,hg] with x h h'
      change |g x*Real.exp (-Q x)-g x*partialExp (degree K) (-Q x)| ≤ _
      rw [← mul_sub,abs_mul]
      have cut := cutoff K (2^q) (Nat.pow_le_pow_right (by decide) hq) h.1 h.2
      push_cast at cut
      apply (le_div_iff₀ (show 0<(2:ℝ)^q by positivity)).2
      have scale:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (abs_nonneg (Real.exp (-Q x) - partialExp (degree K) (-Q x)))) (show 0≤(2:ℝ)^q by positivity)
      nlinarith only [scale,cut,mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (abs_nonneg (Real.exp (-Q x)-partialExp (degree K) (-Q x)))) (show 0≤(2:ℝ)^q by positivity)]
    _ = _ := by simp

theorem table_size (D : ℕ) (support : Finset Exponents)
    (bounded : ∀ e ∈ support, ∀ i, e i ≤ D) : support.card ≤ (D+1)^4 := by
  let code : (e : support) → (Fin 4 → Fin (D+1)) := fun e i =>
    ⟨e.val i,Nat.lt_succ_of_le (bounded e.val e.property i)⟩
  have inj : Function.Injective code := by
    intro e f same; apply Subtype.ext; funext i
    exact congrArg Fin.val (congrFun same i)
  simpa using Fintype.card_le_of_injective code inj

end MostLikelyDelaunay.HullCubature
