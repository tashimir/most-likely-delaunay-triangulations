-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.FailureTransfer
import MostLikelyDelaunay.ObservationMask

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.ExactBlockProduct

variable {B : Type*} [Fintype B] {C : B → Type*} [∀ b, Fintype (C b)]

noncomputable def product (U : ∀ b, Finset (C b)) (mass cap : B → ℝ) : ℝ :=
  (∏ b ∈ Finset.univ.filter (fun b => (U b).card = 0), mass b) *
  (∏ b ∈ Finset.univ.filter (fun b => 0 < (U b).card), cap b)

omit [∀ b, Fintype (C b)] in
private theorem product_eq (U : ∀ b, Finset (C b)) (mass cap : B → ℝ) :
    product U mass cap = ∏ b, if (U b).card = 0 then mass b else cap b := by
  classical
  rw [Finset.prod_ite]
  simp only [product, Nat.pos_iff_ne_zero]

theorem partial_patterns {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : (b : B) → Ω → C b → Bool) (hm : ∀ b, Measurable (f b)) (ind : iIndepFun f μ)
    (U : ∀ b, Finset (C b)) (s : ∀ b, C b → Bool)
    (P : B → ℝ) (cap : ∀ b t, μ.real (f b ⁻¹' {t}) ≤ P b) :
    μ.real {x | ∀ b, PartialReadout.agreesOff (U b) (s b) (f b x)} ≤
      2^(∑ b, (U b).card) * product U (fun b => μ.real (f b ⁻¹' {s b})) P := by
  classical
  let A (b : B) : Set (C b → Bool) := {z | PartialReadout.agreesOff (U b) (s b) z}
  have hmA (b : B) : MeasurableSet (A b) := (A b).toFinite.measurableSet
  have indA := ind.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun b _ => hmA b)
  have inter : (⋂ b ∈ (Finset.univ : Finset B), f b ⁻¹' A b) =
      {x | ∀ b, PartialReadout.agreesOff (U b) (s b) (f b x)} := by ext x; simp [A]
  rw [inter] at indA
  have factor := congrArg ENNReal.toReal indA
  simp only [ENNReal.toReal_prod, ← measureReal_def] at factor
  rw [factor, product_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
  intro b _
  by_cases full : (U b).card = 0
  · have single : A b = {s b} := by ext z; exact PartialReadout.no_holes full _ _
    simp [full,single]
  · rw [ite_eq_right full]
    change μ.real {x | PartialReadout.agreesOff (U b) (s b) (f b x)} ≤ _
    exact PartialReadout.event_bound μ (f b) (hm b) (U b) (s b) (cap b)

omit [∀ b, Fintype (C b)] in

theorem deficit (U : ∀ b, Finset (C b)) (mass cap : B → ℝ) (S : Finset B)
    (hpos : ∀ b, 0 ≤ mass b) (hcap : ∀ b, mass b ≤ cap b) {β : ℝ}
    (full : ∀ b ∈ S, (U b).card = 0)
    (loss : ∀ b ∈ S, mass b ≤ (1-β)*cap b) :
    product U mass cap ≤ (1-β)^S.card * ∏ b, cap b := by
  classical
  rw [product_eq]
  let r (b : B) := if b ∈ S then 1-β else 1
  have step (b : B) : (if (U b).card = 0 then mass b else cap b) ≤ r b * cap b := by
    by_cases sel : b ∈ S
    · simpa [r,sel,full b sel] using loss b sel
    · simp only [r,ite_eq_right sel,one_mul]
      split
      · exact hcap b
      · exact le_rfl
  have ok (b : B) : 0 ≤ (if (U b).card = 0 then mass b else cap b) := by
    split
    · exact hpos b
    · exact (hpos b).trans (hcap b)
  apply (Finset.prod_le_prod₀ (fun b _ => ok b) (fun b _ => step b)).trans_eq
  rw [Finset.prod_mul_distrib]
  congr 1
  simp [r]

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

theorem slice_comparison (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X)
    (f : (b : B) → (ι → X) → C b → Bool) (hm : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (U : ∀ b, Finset (C b)) (s : ∀ b, C b → Bool) (T N : Set (ι → X))
    (L : Set X) (hL : MeasurableSet L) (I : Finset ι) (P : B → ℝ)
    (cap : ∀ b t, (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {t}) ≤ P b)
    (damage : ∑ b, (U b).card ≤ 4*I.card)
    (observed : FailureTransfer.slice T N L I ⊆ FailureTransfer.readEvent f U s)
    (locality : ∀ x y : ι → X, (∀ i, i ∉ I → x i = y i) →
      (x ∈ FailureTransfer.readEvent f U s ↔ y ∈ FailureTransfer.readEvent f U s)) :
    let ρ := Measure.pi (fun _ : ι => μ)
    ρ.real (FailureTransfer.slice T N L I) ≤ (16*μ.real L)^I.card *
      product U (fun b => ρ.real (f b ⁻¹' {s b})) P := by
  classical
  intro ρ
  let A := FailureTransfer.readEvent f U s
  have hmA : MeasurableSet A := MeasurableSet.iInter (fun b => hm b
    (Set.toFinite {t | PartialReadout.agreesOff (U b) (s b) t}).measurableSet) |>.congr
      (by ext x; simp [A,FailureTransfer.readEvent])
  have subset : FailureTransfer.slice T N L I ⊆ {x | ∀ i ∈ I, x i ∈ L} ∩ A :=
    fun x hx => ⟨fun i hi => (hx.2.2 i).1 hi, observed hx⟩
  let F := product U (fun b => ρ.real (f b ⁻¹' {s b})) P
  have hF : 0 ≤ F := by
    dsimp only [F,product]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
      (Finset.prod_nonneg fun b _ => measureReal_nonneg.trans (cap b (s b)))
  have signs : (2:ℝ)^(∑ b, (U b).card) ≤ 16^I.card := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) damage
    rwa [pow_mul,show (2:ℝ)^4=16 by norm_num] at h
  calc
    _ ≤ ρ.real ({x | ∀ i ∈ I, x i ∈ L} ∩ A) := measureReal_mono subset
    _ = (μ.real L)^I.card * ρ.real A := PartialReadout.mask_probability μ x₀ I L hL A hmA locality
    _ ≤ (μ.real L)^I.card * (16^I.card * F) := by
      exact mul_le_mul_of_nonneg_left ((partial_patterns ρ f hm ind U s P cap).trans
        (mul_le_mul_of_nonneg_right signs hF)) (pow_nonneg measureReal_nonneg _)
    _ = _ := by rw [mul_pow]; dsimp only [F]; ring

theorem observed_blocks [DecidableEq B] (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X)
    (f : (b : B) → (ι → X) → C b → Bool) (hm : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (mode : ∀ b, C b → Bool)
    (best : ∀ b t, (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {t}) ≤
      (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {mode b}))
    (support : ∀ b, C b → Finset ι) (seen : ∀ b, C b → Option Bool)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (loc : Sigma C → LatticePacking.Grid) (hinj : Function.Injective loc)
    (apart : ∀ c d : Sigma C, c.1 ≠ d.1 → 16 ≤
      LatticePacking.sqdist (LatticePacking.centre (loc c)) (LatticePacking.centre (loc d)))
    (position : (ι → X) → ι → LatticePacking.Point) (T N : Set (ι → X))
    (L : Set X) (hL : MeasurableSet L) (I : Finset ι)
    (single : ∀ i ∈ I, (ObservationMask.sources support i).card ≤ 2)
    (singleBlock : ∀ i ∈ I, ∀ c ∈ ObservationMask.sources support i,
      ∀ d ∈ ObservationMask.sources support i, c.1=d.1)
    (read : ∀ x ∈ FailureTransfer.slice T N L I, ∀ b j, (∀ i ∈ I, i ∉ support b j) →
      ∀ z, seen b j = some z → f b x j = z)
    (lost : ∀ x ∈ FailureTransfer.slice T N L I, ∀ b j, seen b j = none →
      (∀ i ∈ I, i ∉ support b j) → ∃ i ∈ I, LatticePacking.reaches (position x i) (loc ⟨b,j⟩)) :
    let ρ := Measure.pi (fun _ : ι => μ)
    let U := ObservationMask.missing I support seen
    let s := ObservationMask.value seen
    ρ.real (FailureTransfer.slice T N L I) ≤ (16*μ.real L)^I.card *
      product U (fun b => ρ.real (f b ⁻¹' {s b})) (fun b => ρ.real (f b ⁻¹' {mode b})) ∧
    ((FailureTransfer.slice T N L I).Nonempty →
      (Finset.univ.filter fun b => 0 < (U b).card).card ≤ 2*I.card) := by
  classical
  intro ρ U s
  by_cases wet : (FailureTransfer.slice T N L I).Nonempty
  · obtain ⟨x,hx⟩ := wet
    have counts := ObservationMask.counts I support seen loc hinj apart single singleBlock
      (position x) (lost x hx)
    refine ⟨slice_comparison μ x₀ f hm ind U s T N L hL I _ best counts.1 ?_ ?_,fun _ => counts.2⟩
    · intro y hy b j hj
      have obs := ObservationMask.outside I support seen b j hj
      exact read y hy b j obs.2 _ obs.1
    · intro v w same
      have eq b j (hj : j ∉ U b) := ObservationMask.outside_locality I support seen f depends
        b j hj v w same
      exact ⟨fun hv b j hj => (eq b j hj).symm.trans (hv b j hj),
        fun hw b j hj => (eq b j hj).trans (hw b j hj)⟩
  · refine ⟨?_,fun h => (wet h).elim⟩
    rw [Set.not_nonempty_iff_eq_empty.mp wet,measureReal_empty]
    unfold product
    exact mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) _) <|
      mul_nonneg (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
        (Finset.prod_nonneg fun _ _ => measureReal_nonneg)

end MostLikelyDelaunay.ExactBlockProduct
