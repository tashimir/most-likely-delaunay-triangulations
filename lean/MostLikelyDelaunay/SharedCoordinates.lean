-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.BlockLaw
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.SharedCoordinates

private theorem independent_evaluations {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    iIndepFun (fun i (w : ι → E) => w i) (Measure.pi fun _ : ι => μ) :=
  iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ (y : E) => y) (fun _ => aemeasurable_id)

theorem reindex_iid {ι J E : Type*} [Fintype ι] [Fintype J] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (e : J → ι) (he : Function.Injective e) :
    MeasurePreserving (fun (w : ι → E) j => w (e j))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : J => μ) := by
  have hind := (independent_evaluations (ι := ι) μ).precomp he
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (e j)), ?_⟩
  have h := hind.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j)).aemeasurable)
  change (Measure.pi fun _ : ι => μ).map (fun w j => w (e j)) =
    Measure.pi (fun j => (Measure.pi fun _ : ι => μ).map (Function.eval (e j))) at h
  simpa only [(measurePreserving_eval (fun _ : ι => μ) _).map_eq] using h

def pairs {ι : Type*} (pred : ι → ι) (z : BlockLaw.Shared ι) (i : ι) : ℝ × ℝ :=
  (z.1 (pred i), z.2 i)

theorem pairs_preserve {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (pred : ι → ι) (hp : Function.Injective pred) :
    MeasurePreserving (pairs pred) (BlockLaw.sharedLaw μ) (Measure.pi fun _ : ι => μ.prod μ) := by
  let ν := fun _ : ι => μ
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι ν ν).symm.comp
    ((reindex_iid μ pred hp).prod (MeasurePreserving.id (Measure.pi ν)))

theorem endpoints_preserve {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (pred : ι → ι) (hp : Function.Injective pred) {q r : ι} (hne : q ≠ r) :
    MeasurePreserving (fun z => (pairs pred z q, pairs pred z r)) (BlockLaw.sharedLaw μ)
      ((μ.prod μ).prod (μ.prod μ)) := by
  let η := μ.prod μ
  have hl : MeasurePreserving (fun (w : ι → ℝ × ℝ) => (w q,w r))
      (Measure.pi fun _ : ι => η) (η.prod η) := by
    refine ⟨(measurable_pi_apply q).prodMk (measurable_pi_apply r), ?_⟩
    have h := ((independent_evaluations (ι := ι) η).indepFun hne).map_prod_eq_prod_map_map
      (measurable_pi_apply q).aemeasurable (measurable_pi_apply r).aemeasurable
    simpa only [(measurePreserving_eval (fun _ : ι => η) _).map_eq] using h
  exact hl.comp (pairs_preserve μ pred hp)

def slot {B J ι : Type*} (left right : B → ι) (single : J → ι) : (B ⊕ B) ⊕ J → ι :=
  Sum.elim (Sum.elim left right) single

theorem groups_preserve {ι B J E : Type*} [Fintype ι] [Fintype B] [Fintype J] [MeasurableSpace E]
    (η : Measure E) [IsProbabilityMeasure η] (left right : B → ι) (single : J → ι)
    (hinj : Function.Injective (slot left right single)) :
    MeasurePreserving (fun (w : ι → E) => ((fun x => (w (left x),w (right x))), fun j => w (single j)))
      (Measure.pi fun _ : ι => η)
      ((Measure.pi fun _ : B => η.prod η).prod (Measure.pi fun _ : J => η)) := by
  have h₀ := reindex_iid η (slot left right single) hinj
  have h₁ := measurePreserving_sumPiEquivProdPi (fun _ : (B ⊕ B) ⊕ J => η)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : B ⊕ B => η)
  have h₃ := (measurePreserving_arrowProdEquivProdArrow E E B (fun _ => η) (fun _ => η)).symm
  exact (((h₃.comp h₂).prod (MeasurePreserving.id (Measure.pi fun _ : J => η))).comp h₁).comp h₀

theorem grouped_integral {ι B J : Type*} [Fintype ι] [Fintype B] [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (pred : ι → ι) (hp : Function.Injective pred)
    (left right : B → ι) (single : J → ι) (hinj : Function.Injective (slot left right single))
    (f : B → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (g : J → (ℝ × ℝ) → ℝ)
    (hf : ∀ x, Measurable (f x)) (hg : ∀ j, Measurable (g j)) :
    (∫ z, (∏ x, f x (pairs pred z (left x), pairs pred z (right x))) *
      (∏ j, g j (pairs pred z (single j))) ∂BlockLaw.sharedLaw μ) =
      (∏ x, ∫ e, f x e ∂(μ.prod μ).prod (μ.prod μ)) * (∏ j, ∫ e, g j e ∂μ.prod μ) := by
  let η := μ.prod μ
  let T := fun (z : BlockLaw.Shared ι) =>
    ((fun x => (pairs pred z (left x), pairs pred z (right x))), fun j => pairs pred z (single j))
  let F := fun (u : (B → ((ℝ × ℝ) × (ℝ × ℝ))) × (J → (ℝ × ℝ))) =>
    (∏ x, f x (u.1 x)) * ∏ j, g j (u.2 j)
  have hm : Measurable F := by
    apply Measurable.mul
    · exact Finset.univ.measurable_fun_prod (fun x _ => (hf x).comp ((measurable_pi_apply x).comp measurable_fst))
    · exact Finset.univ.measurable_fun_prod (fun j _ => (hg j).comp ((measurable_pi_apply j).comp measurable_snd))
  have hT : MeasurePreserving T (BlockLaw.sharedLaw μ)
      ((Measure.pi fun _ : B => η.prod η).prod (Measure.pi fun _ : J => η)) :=
    (groups_preserve η left right single hinj).comp (pairs_preserve μ pred hp)
  change (∫ z, F (T z) ∂BlockLaw.sharedLaw μ) = _
  rw [← integral_map (μ := BlockLaw.sharedLaw μ) hT.measurable.aemeasurable hm.aestronglyMeasurable, hT.map_eq]
  change (∫ u, (∏ x, f x (u.1 x)) * (∏ j, g j (u.2 j))
    ∂(Measure.pi fun _ : B => η.prod η).prod (Measure.pi fun _ : J => η)) = _
  rw [integral_prod_mul (fun (t : B → ((ℝ × ℝ) × (ℝ × ℝ))) => ∏ x, f x (t x))
    (fun (t : J → (ℝ × ℝ)) => ∏ j, g j (t j)), integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]

end MostLikelyDelaunay.SharedCoordinates
