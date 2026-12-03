-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.LogConfinement
import Mathlib.Algebra.Polynomial.Eval.Defs

open MeasureTheory Set Polynomial

namespace MostLikelyDelaunay.LogConfinement

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def tail (μ : Measure Ω) (X : Ω → ℝ) (s : ℕ) :=
  μ.real {x | (2:ℝ)^s<X x}

noncomputable def allInside (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (n : ℕ) (bound : ℝ) :=
  (Measure.pi (fun _ : Fin n => μ)).real {z | ∀ i, X (z i)≤bound}

theorem allInside_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hm : Measurable X) (n : ℕ) (bound : ℝ) :
    allInside μ X n bound=(1-μ.real {x | bound<X x})^n := by
  have comp : {x | X x≤bound} = {x | bound<X x}ᶜ := by ext x; simp
  have one : μ.real {x | X x≤bound}=1-μ.real {x | bound<X x} := by
    rw [comp,probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm)]
  rw [← one]
  have event : {z : Fin n → Ω | ∀ i, X (z i)≤bound} =
      Set.univ.pi (fun _ : Fin n => {x | X x≤bound}) := by ext z; simp
  unfold allInside
  rw [event,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp [measureReal_def]

theorem allInside_mono (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (n : ℕ) {a b : ℝ} (h : a≤b) : allInside μ X n a ≤ allInside μ X n b :=
  measureReal_mono (fun _ hz i => (hz i).trans h)

theorem tail_antitone (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    Antitone (tail μ X) := by
  intro a b hab
  exact measureReal_mono (fun x hx => lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hab) hx)

theorem probability_iff_monomial (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hm : Measurable X) : TailLaw (tail μ X) ↔
      ∃ B k : ℕ, 1≤B ∧ 1≤k ∧ ∀ n : ℕ, 1≤n → 1/2≤allInside μ X n (2^((B*n)^k)) := by
  simp_rw [allInside_eq μ hm]
  exact tail_iff_confines (fun _ => measureReal_nonneg) (fun _ => by
    unfold tail; simp) (tail_antitone μ X)

end MostLikelyDelaunay.LogConfinement
