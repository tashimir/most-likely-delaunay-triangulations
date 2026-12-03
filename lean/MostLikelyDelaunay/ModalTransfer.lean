-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.FailureTransfer
import MostLikelyDelaunay.SurvivingMode
import MostLikelyDelaunay.FullPattern

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.ModalTransfer

theorem one_copy {n q β P e bad witness : ℝ} (hP : 0 < P)
    (hb : 0 < β) (hb' : β ≤ 1/2) (confine : 256*n*q ≤ β) (near : e ≤ β*P/8)
    (upper : bad ≤ Real.exp (64*n*q)*(1-β)*P+e)
    (lower : (1-4*n*q)*P-e ≤ witness) :
    bad ≤ (1-5*β/8)*P ∧ (1-9*β/64)*P ≤ witness ∧ bad < witness := by
  have base : 0 < 1-β/4 := by linarith
  have inv : Real.exp (β/4) ≤ 1/(1-β/4) := by
    apply (le_div_iff₀ base).2
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (β/4)) (Real.exp_pos (β/4)).le
    rwa [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne'] at h
  have exp := (Real.exp_le_exp.mpr (by linarith only [confine] : 64*n*q ≤ β/4)).trans inv
  have combined : Real.exp (64*n*q)*(1-β) ≤ 1-3*β/4 := by
    apply (mul_le_mul_of_nonneg_right exp (by linarith : 0≤1-β)).trans
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ base).2
    nlinarith only [sq_nonneg β]
  have hbad := mul_le_mul_of_nonneg_right combined hP.le
  have hw := mul_le_mul_of_nonneg_right (by linarith only [confine] : 1-β/64 ≤ 1-4*n*q) hP.le
  have h₁ : bad ≤ (1-5*β/8)*P := by linarith only [upper,near,hbad]
  have h₂ : (1-9*β/64)*P ≤ witness := by linarith only [lower,near,hw]
  exact ⟨h₁,h₂,h₁.trans_lt ((by nlinarith only [mul_pos hb hP] : (1-5*β/8)*P < (1-9*β/64)*P).trans_le h₂)⟩

theorem every_mode {ι X B T : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] [MeasurableSpace X]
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
    (confine : 256*Fintype.card ι*μ.real L ≤ β)
    (near : (Measure.pi (fun _ : ι => μ)).real N ≤ β/(8*2^Fintype.card (Sigma C)))
    (readable : ∀ t, ¬ success t → ∀ I, (FailureTransfer.slice (geom ⁻¹' {t}) N L I).Nonempty →
      Nonempty (FailureTransfer.Reading μ f (fun b => (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s₀ b}))
        β 1 (geom ⁻¹' {t}) N L I)) :
    ∀ mode, (∀ t, (Measure.pi (fun _ : ι => μ)).real (geom ⁻¹' {t}) ≤
      (Measure.pi (fun _ : ι => μ)).real (geom ⁻¹' {mode})) → success mode := by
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
  have err : ρ.real N ≤ β*P/8 := by
    apply near.trans
    calc
      _ = β*(1/(2:ℝ)^Fintype.card (Sigma C))/8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hb.le) (by norm_num)
  have low := SurvivingMode.lower μ x₀ L hL _ meas s U hu intact (geom ⁻¹' {witness}) N
    (fun x he hn hl => stable x (fun b => funext (fun i => congrFun he ⟨b,i⟩)) hn hl) modeP allP
  intro mode hm
  by_contra fail
  have up := FailureTransfer.upper μ x₀ f hf ind p best hb.le hb' 1 (geom ⁻¹' {mode}) N L hL (readable mode fail)
  simp only [pow_one] at up
  have h := one_copy posP hb hb' confine err up low
  exact (not_lt_of_ge (hm witness)) h.2.2

end MostLikelyDelaunay.ModalTransfer
