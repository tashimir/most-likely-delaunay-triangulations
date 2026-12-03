-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.PartialReadout

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.ReadProduct

theorem upper {Ω B : Type*} [MeasurableSpace Ω] [Fintype B] {C : B → Type*}
    [∀ b, Fintype (C b)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : (b : B) → Ω → C b → Bool) (hf : ∀ b, Measurable (f b)) (ind : iIndepFun f μ)
    (U : ∀ b, Finset (C b)) (s : ∀ b, C b → Bool) (P : B → ℝ) (S : Finset B)
    {β : ℝ} (hcap : ∀ b t, μ.real ((f b) ⁻¹' {t}) ≤ P b)
    (full : ∀ b ∈ S, (U b).card = 0)
    (bad : ∀ b ∈ S, μ.real ((f b) ⁻¹' {s b}) ≤ (1-β)*P b) :
    μ.real {x | ∀ b, PartialReadout.agreesOff (U b) (s b) (f b x)} ≤
      2^(∑ b, (U b).card) * (1-β)^S.card * ∏ b, P b := by
  classical
  let A (b : B) : Set (C b → Bool) := {z | PartialReadout.agreesOff (U b) (s b) z}
  have hm b : MeasurableSet (A b) := (A b).toFinite.measurableSet
  have eq := ind.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun b _ => hm b)
  have hs : (⋂ b ∈ (Finset.univ : Finset B), f b ⁻¹' A b) =
      {x | ∀ b, PartialReadout.agreesOff (U b) (s b) (f b x)} := by ext x; simp [A]
  rw [hs] at eq
  have hreal := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_prod, ← measureReal_def] at hreal
  rw [hreal]
  let r (b : B) := if b ∈ S then 1-β else 1
  have bd (b : B) : μ.real ((f b) ⁻¹' A b) ≤ ((2:ℝ)^(U b).card * r b) * P b := by
    by_cases hc : b ∈ S
    · have eqA : A b = {s b} := by ext z; exact PartialReadout.no_holes (full b hc) _ _
      simpa only [eqA,full b hc,pow_zero,one_mul,r,ite_eq_left hc] using bad b hc
    · change μ.real {x | PartialReadout.agreesOff (U b) (s b) (f b x)} ≤ _
      simpa only [r,ite_eq_right hc,mul_one] using PartialReadout.event_bound μ (f b) (hf b) (U b) (s b) (hcap b)
  apply (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun b _ => bd b)).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  congr 2
  simp [r]

theorem restore {k a d r : ℕ} {β q P : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hq : 0 ≤ q) (hP : 0 ≤ P) (holes : a ≤ 4*k) (chosen : r ≤ d+2*k) :
    q^k * (2^a * (1-β)^d * P) ≤ (64*q)^k * ((1-β)^r*P) := by
  let x := 1-β
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have h1 : x ≤ 1 := by dsimp [x]; linarith
  have hfloor : 1 ≤ 4*x^2 := by dsimp [x]; nlinarith [mul_nonneg (show 0 ≤ 1/2-β by linarith) (show 0 ≤ 3/2-β by linarith)]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hfloor k
  rw [one_pow,mul_pow,← pow_mul] at hb
  have hpow := pow_le_pow_of_le_one hx h1 chosen
  rw [pow_add] at hpow
  have cmp : x^d ≤ 4^k*x^r := by
    calc
      x^d = x^d*1 := (mul_one _).symm
      _ ≤ x^d*(4^k*x^(2*k)) := mul_le_mul_of_nonneg_left hb (pow_nonneg hx _)
      _ = 4^k*(x^d*x^(2*k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) holes
  change q^k * (2^a * x^d * P) ≤ (64*q)^k * (x^r*P)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul n cmp (pow_nonneg hx _) (by positivity)) hP) (pow_nonneg hq k)).trans_eq
  rw [pow_mul,show (2:ℝ)^4=16 by norm_num,show (64:ℝ)=16*4 by norm_num,mul_pow,mul_pow]
  ring

end MostLikelyDelaunay.ReadProduct
