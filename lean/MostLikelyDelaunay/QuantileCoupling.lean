-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.HistogramBound
import Mathlib.Data.Nat.Choose.Basic

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.QuantileCoupling

theorem critical_bin {q : ℕ} (bin : ℝ → Fin q) (mono : Monotone bin)
    (rep : Fin q → ℝ) (inside : ∀ j, bin (rep j)=j)
    (x z : ℝ) (critical : z∈Set.uIcc x (rep (bin x))) : bin z=bin x := by
  rcases le_total x (rep (bin x)) with h | h
  · rw [Set.uIcc_of_le h] at critical
    exact le_antisymm ((mono critical.2).trans_eq (inside _)) (mono critical.1)
  · rw [Set.uIcc_of_ge h] at critical
    exact le_antisymm (mono critical.2) ((inside _).symm.trans_le (mono critical.1))

theorem scalar_change {T : Type*} {q : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (bin : ℝ → Fin q) (mono : Monotone bin) (rep : Fin q → ℝ) (inside : ∀ j, bin (rep j)=j)
    (uniform : ∀ j, μ.real {x | bin x=j}≤1/(q:ℝ)) (out : ℝ → T) (roots : Finset ℝ)
    (crosses : ∀ x, out x ≠ out (rep (bin x)) → ∃ z∈roots, z∈Set.uIcc x (rep (bin x))) :
    μ.real {x | out x≠out (rep (bin x))}≤roots.card/(q:ℝ) := by
  let f := fun z : ℝ => {x : ℝ | bin x=bin z}
  have sub : {x | out x≠out (rep (bin x))} ⊆ ⋃ z∈roots,f z := by
    intro x h
    obtain ⟨z,hz,hit⟩ := crosses x h
    exact Set.mem_iUnion₂.mpr ⟨z,hz,(critical_bin bin mono rep inside x z hit).symm⟩
  calc
    _ ≤ _ := measureReal_mono sub (measure_ne_top μ _)
    _ ≤ _ := measureReal_biUnion_finset_le roots f
    _ ≤ ∑ _z∈roots,1/(q:ℝ) := Finset.sum_le_sum (fun z _ => uniform (bin z))
    _ = _ := by simp [div_eq_mul_inv]

theorem conditional_step {Y : Type*} [MeasurableSpace Y]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (A : Set (ℝ × Y)) (hm : MeasurableSet A) {b : ℝ} (hb : 0≤b)
    (sections : ∀ y, μ.real ((fun x => (x,y)) ⁻¹' A)≤b) :
    (μ.prod ν).real A≤b := by
  have le : μ.prod ν A ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply_symm hm]
    calc
      _ ≤ ∫⁻ _y, ENNReal.ofReal b ∂ν := lintegral_mono (fun y =>
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
          ((sections y).trans_eq (ENNReal.toReal_ofReal hb).symm))
      _ = _ := by simp
  exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr le).trans_eq
    (ENNReal.toReal_ofReal hb)

theorem hybrid {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → T) (b : ℝ) (k : ℕ) (steps : ∀ i<k, μ.real {x | f i x≠f (i+1) x}≤b) :
    μ.real {x | f 0 x≠f k x}≤k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have sub : {x | f 0 x≠f (k+1) x} ⊆ {x | f 0 x≠f k x} ∪ {x | f k x≠f (k+1) x} := by
      intro x h; by_cases eqn : f 0 x=f k x
      · exact Or.inr (fun eq2 => h (eqn.trans eq2))
      · exact Or.inl eqn
    have two := (measureReal_mono sub (measure_ne_top μ _)).trans (measureReal_union_le ..)
    have prev := ih (fun i hi => steps i (by omega))
    push_cast; linarith only [two,prev,steps k (by omega)]

theorem root_count (n : ℕ) :
    2*((n-1).choose 2+2*(n-1).choose 3)≤n^3 := by
  cases n with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_sub_one]
    have two := Nat.descFactorial_le_pow k 2
    have three := Nat.descFactorial_le_pow k 3
    rw [Nat.descFactorial_eq_factorial_mul_choose] at two three
    norm_num [Nat.factorial] at two three
    nlinarith only [two,three,Nat.zero_le ((k.choose 3)),Nat.zero_le (k^2),Nat.zero_le k]

theorem event_difference {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → T) (E : Set T) :
    |μ.real (f ⁻¹' E)-μ.real (g ⁻¹' E)|≤μ.real {x | f x≠g x} := by
  have one (a b : Ω → T) : μ.real (a ⁻¹' E)≤μ.real (b ⁻¹' E)+μ.real {x | a x≠b x} := by
    have sub : a ⁻¹' E ⊆ b ⁻¹' E ∪ {x | a x≠b x} := by
      intro x hx; by_cases eqn : a x=b x
      · exact Or.inl (eqn ▸ hx : b x∈E)
      · exact Or.inr eqn
    exact (measureReal_mono sub (measure_ne_top μ _)).trans (measureReal_union_le ..)
  rw [abs_le]
  have first := one f g
  have second := one g f
  have symm : {x | g x≠f x}={x | f x≠g x} := by ext x; exact ne_comm
  rw [symm] at second
  constructor <;> linarith

theorem quantile_bound {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → T) {n q : ℕ} (hq : 0<q)
    (step : ∀ i<2*n, μ.real {x | f i x≠f (i+1) x}≤
      (((n-1).choose 2:ℝ)+2*((n-1).choose 3:ℝ))/q) (E : Set T) :
    |μ.real (f 0 ⁻¹' E)-μ.real (f (2*n) ⁻¹' E)|≤(n:ℝ)^4/q := by
  have diff := (event_difference μ (f 0) (f (2*n)) E).trans (hybrid μ f _ _ step)
  have count : 2*(((n-1).choose 2:ℝ)+2*((n-1).choose 3:ℝ))≤(n:ℝ)^3 := by exact_mod_cast root_count n
  have h := mul_le_mul_of_nonneg_right count (show 0≤(n:ℝ) by positivity)
  apply diff.trans
  push_cast
  field_simp
  linarith only [h]

end MostLikelyDelaunay.QuantileCoupling
