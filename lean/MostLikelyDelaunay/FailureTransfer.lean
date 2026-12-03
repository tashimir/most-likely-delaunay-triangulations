-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ReadProduct

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FailureTransfer

variable {ι X B : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [Fintype B]
variable {C : B → Type*} [∀ b, Fintype (C b)]

def readEvent (f : ∀ b, (ι → X) → C b → Bool) (U : ∀ b, Finset (C b)) (s : ∀ b, C b → Bool) :
    Set (ι → X) := {x | ∀ b, PartialReadout.agreesOff (U b) (s b) (f b x)}

def slice (T N : Set (ι → X)) (L : Set X) (I : Finset ι) : Set (ι → X) :=
  {x | x ∈ T ∧ x ∉ N ∧ ∀ i, (i ∈ I ↔ x i ∈ L)}

structure Reading (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ∀ b, (ι → X) → C b → Bool) (P : B → ℝ) (β : ℝ) (r : ℕ)
    (T N : Set (ι → X)) (L : Set X) (I : Finset ι) where
  holes : ∀ b, Finset (C b)
  pattern : ∀ b, C b → Bool
  selected : Finset B
  cell_count : ∑ b, (holes b).card ≤ 4*I.card
  block_count : r ≤ selected.card + 2*I.card
  determined : ∀ b ∈ selected, (holes b).card = 0
  loss : ∀ b ∈ selected, (Measure.pi (fun _ : ι => μ)).real ((f b) ⁻¹' {pattern b}) ≤ (1-β)*P b
  reads : slice T N L I ⊆ readEvent f holes pattern
  local_read : ∀ x y : ι → X, (∀ i, i ∉ I → x i = y i) →
    (x ∈ readEvent f holes pattern ↔ y ∈ readEvent f holes pattern)

theorem slice_bound (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X)
    (f : ∀ b, (ι → X) → C b → Bool) (hm : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ))) (P : B → ℝ)
    (cap : ∀ b t, (Measure.pi (fun _ : ι => μ)).real ((f b) ⁻¹' {t}) ≤ P b)
    {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 1/2) (r : ℕ) (T N : Set (ι → X))
    (L : Set X) (hL : MeasurableSet L) (I : Finset ι)
    (R : Reading μ f P β r T N L I) :
    (Measure.pi (fun _ : ι => μ)).real (slice T N L I) ≤
      (64*μ.real L)^I.card * ((1-β)^r*∏ b, P b) := by
  classical
  let ρ := Measure.pi (fun _ : ι => μ)
  let A := readEvent f R.holes R.pattern
  have hmA : MeasurableSet A := MeasurableSet.iInter (fun b => hm b
    (Set.toFinite {t | PartialReadout.agreesOff (R.holes b) (R.pattern b) t}).measurableSet) |>.congr
      (by ext x; simp [A,readEvent])
  have sub : slice T N L I ⊆ {x | ∀ i ∈ I, x i ∈ L} ∩ A := by
    intro x hx
    exact ⟨fun i hi => (hx.2.2 i).1 hi, R.reads hx⟩
  have hprod := ReadProduct.upper ρ f hm ind R.holes R.pattern P R.selected
    cap R.determined R.loss
  have hP : 0 ≤ ∏ b, P b := Finset.prod_nonneg fun b _ => measureReal_nonneg.trans (cap b (R.pattern b))
  calc
    _ ≤ ρ.real ({x | ∀ i ∈ I, x i ∈ L} ∩ A) := measureReal_mono sub
    _ = _ := PartialReadout.mask_probability μ x₀ I L hL A hmA R.local_read
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (pow_nonneg measureReal_nonneg _)
    _ ≤ _ := ReadProduct.restore hβ hb measureReal_nonneg hP R.cell_count R.block_count

theorem upper (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X)
    (f : ∀ b, (ι → X) → C b → Bool) (hm : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ))) (P : B → ℝ)
    (cap : ∀ b t, (Measure.pi (fun _ : ι => μ)).real ((f b) ⁻¹' {t}) ≤ P b)
    {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 1/2) (r : ℕ) (T N : Set (ι → X))
    (L : Set X) (hL : MeasurableSet L)
    (readable : ∀ I : Finset ι, (slice T N L I).Nonempty → Nonempty (Reading μ f P β r T N L I)) :
    let ρ := Measure.pi (fun _ : ι => μ)
    ρ.real T ≤ Real.exp (64 * Fintype.card ι * μ.real L) * (1-β)^r * (∏ b, P b) + ρ.real N := by
  classical
  intro ρ
  let q := μ.real L
  let u := (Finset.univ : Finset ι)
  let Z := (1-β)^r * ∏ b, P b
  have hp (b : B) : 0 ≤ P b := measureReal_nonneg.trans (cap b (fun _ => false))
  have hZ : 0 ≤ Z := mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun i _ => hp i)
  have hq : 0 ≤ q := measureReal_nonneg
  have sub : T ⊆ (⋃ I ∈ u.powerset, slice T N L I) ∪ N := by
    intro x hx
    by_cases hn : x ∈ N
    · exact Or.inr hn
    · left
      let I := u.filter (fun i => x i ∈ L)
      apply Set.mem_iUnion₂.mpr
      exact ⟨I,Finset.mem_powerset.mpr (Finset.filter_subset ..),hx,hn,fun i => by simp [I,u]⟩
  have per (I : Finset ι) : ρ.real (slice T N L I) ≤ (64*q)^I.card * Z := by
    by_cases he : (slice T N L I).Nonempty
    · exact slice_bound μ x₀ f hm ind P cap hβ hb r T N L hL I (readable I he).some
    · rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty]
      positivity
  have sum : (∑ I ∈ u.powerset, (64*q)^I.card) = (1+64*q)^Fintype.card ι := by
    have h := Finset.prod_one_add (f := fun _ : ι => 64*q) u
    simpa only [Finset.prod_const,Finset.card_univ,u] using h.symm
  have hex : (1+64*q)^Fintype.card ι ≤ Real.exp (64*Fintype.card ι*q) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1+64*q by positivity)
      (show 1+64*q ≤ Real.exp (64*q) by linarith only [Real.add_one_le_exp (64*q)]) (Fintype.card ι)
    rw [← Real.exp_nat_mul] at h
    convert h using 2
    ring
  have tot := (measureReal_biUnion_finset_le (μ := ρ) u.powerset (slice T N L)).trans
    (Finset.sum_le_sum (fun i _ => per i))
  rw [← Finset.sum_mul,sum] at tot
  have comb := (measureReal_mono (μ := ρ) sub).trans (measureReal_union_le _ _)
  have bd := tot.trans (mul_le_mul_of_nonneg_right hex hZ)
  dsimp [Z,q] at bd
  linarith only [comb,bd]

end MostLikelyDelaunay.FailureTransfer
