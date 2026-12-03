-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullLabelDecoder
import Mathlib.Tactic

namespace MostLikelyDelaunay.HullCalibration

open HullScore HullDecoding

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def factor (S : Finset I) (p : I → ℝ) (i : I) :=
  if i ∈ S then p i else 1 - p i

noncomputable def pattern (S : Finset I) (p : I → ℝ) := ∏ i, factor S p i

noncomputable def opening (c ℓ : ℝ) (a : I → ℕ) (i : I) :=
  let r := Real.exp (-c * (ℓ * a i))
  r / (1 + r)

omit [Fintype I] [DecidableEq I] in
private theorem odds (c ℓ : ℝ) (a : I → ℕ) (i : I) :
    opening c ℓ a i = (1-opening c ℓ a i) * Real.exp (-c*(ℓ*a i)) := by
  unfold opening
  have pos : 0 < 1+Real.exp (-c*(ℓ*a i)) := by positivity
  dsimp only; field_simp; ring

theorem ideal_probability (B c ℓ : ℝ) (a : I → ℕ) (S : Finset I) :
    pattern S (opening c ℓ a) * (B + ∑ i ∈ S, ℓ*(a i:ℝ)) =
    (∏ i, (1-opening c ℓ a i)) * score B c (ℓ*weight a S) := by
  classical
  let p := opening c ℓ a
  have f (i : I) : factor S p i = (1-p i) * (if i∈S then Real.exp (-c*(ℓ*a i)) else 1) := by
    by_cases h : i∈S
    · simpa [factor,h,p] using odds c ℓ a i
    · simp [factor,h]
  have q : ∑ i ∈ S, ℓ*(a i:ℝ) = ℓ*weight a S := by simp [weight,Finset.mul_sum]
  have ex : (∏ i ∈ S, Real.exp (-c*(ℓ*a i))) = Real.exp (-c*(ℓ*weight a S)) := by
    rw [←Real.exp_sum, ← Finset.mul_sum,q]
  have fp : pattern S p = (∏ i, (1-p i))*Real.exp (-c*(ℓ*weight a S)) := by
    simp only [pattern,f,Finset.prod_mul_distrib]
    congr 1
    simpa using ex
  change pattern S p * _ = (∏ i, (1-p i))*_
  rw [q,fp]; unfold score; ring

omit [Fintype I] in
private theorem bounded_factor (S : Finset I) {p : I → ℝ} (hp : ∀ i, p i∈Set.Icc 0 1) (i : I) :
    factor S p i ∈ Set.Icc 0 1 := by
  by_cases h : i∈S
  · simpa [factor,h] using hp i
  · simp only [factor,h,ite_false,Set.mem_Icc]; constructor <;> linarith [(hp i).1,(hp i).2]

omit [Fintype I] in
private theorem bounded_prod (J : Finset I) {f : I → ℝ} (hf : ∀ i, f i∈Set.Icc 0 1) :
    (∏ i ∈ J, f i) ∈ Set.Icc 0 1 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
      rw [Finset.prod_insert hi]
      exact ⟨mul_nonneg (hf i).1 ih.1, (mul_le_mul_of_nonneg_right (hf i).2 ih.1).trans (by simpa using ih.2)⟩

omit [Fintype I] in
private theorem prod_error (J : Finset I) {f g : I → ℝ} {β : ℝ}
    (hf : ∀ i, f i∈Set.Icc 0 1) (hg : ∀ i, g i∈Set.Icc 0 1)
    (err : ∀ i, |f i-g i|≤β) :
    |(∏ i∈J, f i) - (∏ i∈J, g i)| ≤ J.card * β := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    let F := ∏ j ∈ J, f j
    let G := ∏ j ∈ J, g j
    have mul1 : |(f i-g i)*F| ≤ β := by
      rw [abs_mul,abs_of_nonneg (bounded_prod J hf).1]
      exact (mul_le_mul_of_nonneg_left (bounded_prod J hf).2 (abs_nonneg _)).trans (by simpa using err i)
    have mul2 : |g i*(F-G)| ≤ J.card*β := by
      rw [abs_mul,abs_of_nonneg (hg i).1]
      exact (mul_le_mul_of_nonneg_right (hg i).2 (abs_nonneg _)).trans (by simpa [F,G] using ih)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    change |f i*F-g i*G| ≤ _
    rw [show f i*F-g i*G=(f i-g i)*F+g i*(F-G) by ring]
    calc
      _ ≤ |(f i-g i)*F|+|g i*(F-G)| := abs_add_le ..
      _ ≤ _ := by push_cast; linarith

theorem pattern_error (S : Finset I) {p q : I → ℝ} {β : ℝ}
    (hp : ∀ i, p i∈Set.Icc 0 1) (hq : ∀ i, q i∈Set.Icc 0 1)
    (err : ∀ i, |p i-q i|≤β) :
    |pattern S p-pattern S q| ≤ Fintype.card I * β := by
  apply prod_error Finset.univ (bounded_factor S hp) (bounded_factor S hq)
  intro i
  by_cases h : i∈S
  · simpa [factor,h] using err i
  · simpa [factor,h,abs_sub_comm] using err i

theorem calibration_error (S : Finset I) {p q w v : I → ℝ} {B β : ℝ}
    (hp : ∀ i, p i∈Set.Icc 0 1) (hq : ∀ i, q i∈Set.Icc 0 1)
    (pe : ∀ i, |p i-q i|≤β) (we : ∀ i, |w i-v i|≤β) (hβ : 0≤β)
    (total : |B+∑ i∈S, w i|≤2) :
    |pattern S p*(B+∑ i∈S,w i)-pattern S q*(B+∑ i∈S,v i)| ≤ 3*Fintype.card I*β := by
  let W := B+∑ i ∈ S,w i
  let V := B+∑ i ∈ S,v i
  have hq' : pattern S q ∈ Set.Icc 0 1 := bounded_prod Finset.univ (bounded_factor S hq)
  have e1 : |(pattern S p-pattern S q)*W| ≤ (Fintype.card I*β)*2 := by
    rw [abs_mul]
    exact mul_le_mul (pattern_error S hp hq pe) total (abs_nonneg _) (by positivity)
  have eW : |W-V| ≤ Fintype.card I*β := by
    change |(B+_)-(B+_)| ≤ _
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i∈S, |w i-v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i∈S, β := Finset.sum_le_sum fun i _ => we i
      _ = S.card * β := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_le_univ) hβ
  have e2 : |pattern S q*(W-V)| ≤ Fintype.card I*β := by
    rw [abs_mul, abs_of_nonneg hq'.1]
    exact (mul_le_mul_of_nonneg_right hq'.2 (abs_nonneg _)).trans (by simpa using eW)
  change |pattern S p*W-pattern S q*V| ≤ _
  rw [show pattern S p*W-pattern S q*V=(pattern S p-pattern S q)*W+pattern S q*(W-V) by ring]
  calc
    _ ≤ |(pattern S p-pattern S q)*W|+|pattern S q*(W-V)| := abs_add_le ..
    _ ≤ _ := by linarith

end MostLikelyDelaunay.HullCalibration
