-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.Amplification

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.AmplifiedReading

theorem every_qualified {ι X B T : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] [MeasurableSpace X]
    {C : B → Type*} [∀ b,Fintype (C b)]
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X) (hL : MeasurableSet L)
    (f : ∀ b, (ι → X) → C b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (U : ι → Finset (Sigma C)) (hu : ∀ i, (U i).card ≤ 2)
    (intact : ∀ i (x y : ι → X), (∀ j, j ≠ i → x j = y j) → ∀ j, j ∉ U i →
      FullPattern.flatten f x j = FullPattern.flatten f y j)
    (s₀ : ∀ b, C b → Bool)
    (best : ∀ b s, (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s}) ≤
      (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s₀ b}))
    (geom : (ι → X) → T) (success : T → Prop) (N : Set (ι → X))
    (witness : T) (stable : ∀ x, (∀ b, f b x = s₀ b) → x ∉ N → (∀ i, x i ∉ L) → geom x = witness)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1/2)
    {c : ℝ} (hc : 0<c) (hc' : c≤1) {r : ℕ}
    (copies : Real.log (1/c)+4≤(r:ℝ)*β)
    (confine : 64*Fintype.card ι*μ.real L ≤ 1)
    (near : (Measure.pi (fun _ : ι => μ)).real N ≤ c/(8*2^Fintype.card (Sigma C)))
    (readable : ∀ t, ¬ success t → ∀ I, (FailureTransfer.slice (geom ⁻¹' {t}) N L I).Nonempty →
      Nonempty (FailureTransfer.Reading μ f (fun b => (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s₀ b}))
        β r (geom ⁻¹' {t}) N L I)) :
    ∀ out, (∀ t, c*(Measure.pi (fun _ : ι => μ)).real (geom ⁻¹' {t}) ≤
      (Measure.pi (fun _ : ι => μ)).real (geom ⁻¹' {out})) → success out := by
  classical
  let ρ := Measure.pi (fun _ : ι => μ)
  let p b := ρ.real (f b ⁻¹' {s₀ b})
  let s (j : Sigma C) := s₀ j.1 j.2
  let P := ∏ b, p b
  have modeP : ρ.real ((FullPattern.flatten f) ⁻¹' {s}) = P := FullPattern.mass ρ f ind s
  have allP (z : Sigma C → Bool) : ρ.real ((FullPattern.flatten f) ⁻¹' {z}) ≤ P := by
    rw [FullPattern.mass ρ f ind z]
    exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun b _ => best b _
  have meas := FullPattern.measurable_flatten f hf
  have hfloor := FullPattern.modal_floor ρ _ meas allP
  have posP : 0 < P := (by positivity : 0 < 1/(2:ℝ)^Fintype.card (Sigma C)).trans_le hfloor
  have err : ρ.real N ≤ c*P/8 := by
    apply near.trans
    calc
      _ = c*(1/(2:ℝ)^Fintype.card (Sigma C))/8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hc.le) (by norm_num)
  have low := SurvivingMode.lower μ x₀ L hL _ meas s U hu intact (geom ⁻¹' {witness}) N
    (fun x he hn hl => stable x (fun b => funext (fun i => congrFun he ⟨b,i⟩)) hn hl) modeP allP
  intro out qualified
  by_contra fail
  have up := FailureTransfer.upper μ x₀ f hf ind p best hb.le hb' r (geom ⁻¹' {out}) N L hL (readable out fail)
  have limits := Amplification.strict_gap hc hc' hb hb' posP copies confine err up low
  exact (not_lt_of_ge (qualified witness)) limits.2.2

end MostLikelyDelaunay.AmplifiedReading
