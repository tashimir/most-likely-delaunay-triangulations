-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.CycleFormula

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FieldCenter

open BlockLaw BridgeTerms LocalMeans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def entry (i j : ι) : ℝ ≃ᵐ ℝ :=
  if j = i then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

private def reflect (i : ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight (entry i)

omit [Fintype ι] in
private theorem reflect_at (i j : ι) (u : ι → ℝ) :
    reflect i u j = if j = i then -u j else u j := by
  change entry i j (u j) = _
  by_cases e : j = i <;> simp [entry,e]

private theorem coord_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsym : MeasurePreserving (fun y : ℝ => -y) μ μ)
    (i : ι) : MeasurePreserving (reflect i) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  apply measurePreserving_pi (fun _ : ι => μ) (fun _ : ι => μ) (f := fun j => ⇑(entry i j))
  intro j
  by_cases hj : j = i
  · simpa [entry, hj] using hsym
  · simp [entry, hj]
    exact MeasurePreserving.id μ

theorem weighted_main (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun y : ℝ => -y) μ μ) (g : CellTests.LinearCycle ι)
    (d : ι) (S : Finset ι) (a : ι → ℝ) (η : Shared ι → ℝ)
    (hd : d ∉ S) (ha : ∀ i, |a i| ≤ 1) (hη : Measurable η) {B : ℝ} (hb : ∀ z, |η z| ≤ B)
    (hloc : ∀ z z' : Shared ι, z.1 d = z'.1 d → z.1 (g.predecessor d) = z'.1 (g.predecessor d) →
      z.2 d = z'.2 d → η z = η z')
    (heven : ∀ z : Shared ι, η (-z.1,-z.2) = η z) :
    (∫ z, η z * ∏ i ∈ S, (1 + a i * mainPart (cdf μ) g.a i z.1) ∂sharedLaw μ) =
      ∫ z, η z ∂sharedLaw μ := by
  classical
  let π := Measure.pi fun _ : ι => μ
  let f (i : ι) (u : ι → ℝ) := a i * mainPart (cdf μ) g.a i u
  let T (H : Finset ι) (z : Shared ι) := η z * ∏ i ∈ H, f i z.1
  have hF := measurable_cdf μ
  have hm (i : ι) : Measurable (fun z : Shared ι => f i z.1) := by dsimp [f,mainPart]; fun_prop
  have hInt (H : Finset ι) : Integrable (T H) (sharedLaw μ) := by
    let _ : IsProbabilityMeasure (sharedLaw (ι := ι) μ) := by unfold sharedLaw; infer_instance
    apply (integrable_const (μ := sharedLaw μ) B).mono' ((hη.mul (H.measurable_fun_prod (fun i _ => hm i))).aestronglyMeasurable)
    filter_upwards with z
    change |η z * ∏ i ∈ H, f i z.1| ≤ B
    rw [abs_mul,Finset.abs_prod]
    apply (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_) (abs_nonneg _)).trans
    · simpa using hb z
    · intro i _
      have h := cdf_mem_unit μ (g.a i * z.1 i)
      dsimp [f,mainPart]
      rw [abs_mul]
      calc
        _ ≤ 1 * |2 * cdf μ (g.a i * z.1 i) - 1| := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have oddF (i : ι) (t : ℝ) :
      a i * (2*cdf μ (g.a i * -t)-1) = -(a i * (2*cdf μ (g.a i*t)-1)) := by
    rw [mul_neg, Parity.cdf_neg μ hsym]; ring
  have vanishes (H : Finset ι) (hHS : H ⊆ S) (hne : H ≠ ∅) :
      (∫ z, T H z ∂sharedLaw μ) = 0 := by
    have negating (R : Shared ι ≃ᵐ Shared ι) (hR : MeasurePreserving R (sharedLaw μ) (sharedLaw μ))
        (hz : ∀ z, T H (R z) = - T H z) : (∫ z, T H z ∂sharedLaw μ) = 0 := by
      have hh := hR.integral_comp' (T H)
      change (∫ z, T H (R z) ∂sharedLaw μ) = _ at hh
      simp_rw [hz] at hh
      rw [integral_neg] at hh
      linarith
    by_cases sub : H ⊆ {g.predecessor d}
    · have h1 := (Finset.subset_singleton_iff.mp sub).resolve_left hne
      let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.neg ℝ)
      have hp : MeasurePreserving e π π := measurePreserving_pi (fun _ : ι => μ) (fun _ : ι => μ) (fun _ => hsym)
      apply negating (e.prodCongr e) (hp.prod hp)
      intro z
      change η (-z.1,-z.2) * (∏ i ∈ H, f i (-z.1)) = -(η z * ∏ i ∈ H, f i z.1)
      rw [heven,h1]
      simp only [Finset.prod_singleton]
      have hf : f (g.predecessor d) (-z.1) = -f (g.predecessor d) z.1 :=
        oddF (g.predecessor d) (z.1 (g.predecessor d))
      rw [hf,mul_neg]
    · obtain ⟨i,hi,hp⟩ := Finset.not_subset.mp sub
      have hpi : g.predecessor d ≠ i := Ne.symm (by simpa using hp)
      have hdi : d ≠ i := fun hh => hd (hh ▸ hHS hi)
      let R := (reflect i).prodCongr (MeasurableEquiv.refl (ι → ℝ))
      apply negating R ((coord_preserving μ hsym i).prod (MeasurePreserving.id π))
      intro z
      have hw : η (R z) = η z := hloc (R z) z (by change reflect i z.1 d = _; simp [reflect_at,hdi])
        (by change reflect i z.1 (g.predecessor d) = _; simp [reflect_at,hpi]) rfl
      have hrest : (∏ j ∈ H.erase i, f j (reflect i z.1)) = ∏ j ∈ H.erase i, f j z.1 :=
        Finset.prod_congr rfl fun j hj => by simp [f, mainPart, reflect_at, (Finset.mem_erase.mp hj).1]
      have hflip : f i (reflect i z.1) = - f i z.1 := by
        unfold f mainPart
        simp only [reflect_at, ite_true, eq_self]
        exact oddF i (z.1 i)
      change η (R z) * (∏ j ∈ H, f j (reflect i z.1)) = -(η z * ∏ j ∈ H, f j z.1)
      rw [hw, ← H.mul_prod_erase (fun j => f j (reflect i z.1)) hi,
        ← H.mul_prod_erase (fun j => f j z.1) hi, hflip, hrest]; ring
  have expn (z : Shared ι) : η z * (∏ i ∈ S, (1 + a i * mainPart (cdf μ) g.a i z.1)) =
      ∑ H ∈ S.powerset, T H z := by
    unfold T; rw [← Finset.mul_sum, ← Finset.prod_one_add]
  simp_rw [expn]
  rw [integral_finsetSum _ (fun H _ => hInt H), Finset.sum_eq_single ∅]
  · simp [T]
  · exact fun H hH hne => vanishes H (Finset.mem_powerset.mp hH) hne
  · simp

end MostLikelyDelaunay.FieldCenter
