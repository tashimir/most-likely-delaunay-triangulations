-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullLabelEvent
import MostLikelyDelaunay.HullProbe

namespace MostLikelyDelaunay.HullNoncanonical
open Set IncirclePolynomial MeasureTheory ProbabilityTheory HullFixedLabels
open HullGeometry HullSupport HullGaussianRegion HullLabelEvent
open HullAntiConcentration

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

def other {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point) :
    Set ((Fin m→Point) × Point) :=
  (⋃ S : Finset (Fin m),labelEvent (pos m) cen s o S)ᶜ

private theorem no_collision {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin m=>standardPair)).prod standardPair,
      ∀ k, o+x.2≠old (fun i=>cen i+s i • x.1 i) k := by
  rw [ae_all_iff]
  intro k
  have mloc : Measurable (fun x : (Fin m→Point) × Point=>old (fun i=>cen i+s i • x.1 i) k) := by
    cases k with
    | inl a=> exact measurable_const
    | inr i=>change Measurable (fun x : (Fin m→Point) × Point=>cen i+s i • x.1 i);fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) mloc).compl).2
  filter_upwards with z
  let p:=old (fun i=>cen i+s i • z i) k
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have zero : standardPair (({p.1-o.1}:Set ℝ) ×ˢ (univ:Set ℝ))=0 := by simp [standardPair]
  rw [ae_iff]
  apply measure_mono_null _ zero
  intro y h
  have e : o+y=p := by simpa [p] using h
  exact ⟨show y.1=p.1-o.1 by
    have v:=congrArg Prod.fst e;change o.1+y.1=p.1 at v;linarith,trivial⟩

private theorem core_meas (m : ℕ) (o : Point) : MeasurableSet {y:Point|o+y∈core m} := by
  rw [←core_range]
  exact ((Set.finite_range (pos m)).isCompact_convexHull ℝ).isClosed.measurableSet.preimage
    (continuous_const.add continuous_id).measurable

theorem probability {m : ℕ} (hm:0<m) (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point) :
    ((Measure.pi (fun _ : Fin m=>standardPair)).prod standardPair).real (other cen s o) ≤
      (Measure.pi (fun _ : Fin m=>standardPair)).real (outside cen s) +
        (1-standardPair.real {y : Point | o+y∈core m}) := by
  classical
  let P := Measure.pi (fun _ : Fin m=>standardPair)
  let B := {y:Point|o+y∈core m}
  let E := outside cen s ×ˢ (univ:Set Point) ∪ (univ:Set (Fin m→Point)) ×ˢ Bᶜ
  have inc : other cen s o ≤ᵐ[P.prod standardPair] E := by
    filter_upwards [no_collision cen s o] with x diff
    rintro nx
    by_cases bad : x.1∈outside cen s
    · exact Or.inl ⟨bad,trivial⟩
    by_cases out : x.2∈Bᶜ
    · exact Or.inr ⟨trivial,out⟩
    have g : ∀i : Fin m, x.1∈
        {z:Fin m→Point | |(cen i+s i • z i).1-(middle m i).1|≤1/(m+1:ℝ)} ∩
        {z:Fin m→Point | |(cen i+s i • z i).2-(middle m i).2|≤1} := by
      simpa [outside] using bad
    have hp : o+x.2∈core m := by simpa [B] using out
    let X := fun i=>cen i+s i • x.1 i
    let S := Finset.univ.filter fun i:Fin m=>height m i (X i)<0
    have ins : o+x.2∈convexHull ℝ (range (old X)) := by
      rw [←core_range] at hp
      have incl : range (pos m) ⊆ range (old X) := fun _ ⟨a,ha⟩=>⟨.inl a,ha⟩
      exact convexHull_mono incl hp
    exact (nx (mem_iUnion.mpr ⟨S,(labels_iff hm cen s o S x.1 x.2
      (fun i=>(g i).1) (fun i=>(g i).2) diff).mpr ⟨fun i=>by simp [S,X],ins⟩⟩)).elim
  calc _ ≤ (P.prod standardPair).real E := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
       _ ≤ _ := by
         apply (measureReal_union_le (μ:=P.prod standardPair) _ _).trans
         rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
           mul_one,one_mul,measureReal_compl (core_meas m o)]
         rw [probReal_univ]

theorem budget {m q : ℕ} (hm:0<m) (hq:0<q) (cen : Fin m→Point) (s : Fin m→ℝ)
    (hx:∀i,|(cen i).1-(middle m i).1| + |s i| * (q+2:ℝ) ≤ 1/(m+1:ℝ))
    (hy:∀i,|(cen i).2-(middle m i).2| + |s i| * (q+2:ℝ) ≤ 1) :
    ((Measure.pi (fun _ : Fin m=>standardPair)).prod standardPair).real
      (other cen s (10*m,10*(m:ℝ)^2)) ≤ (m:ℝ)/2^q+1/(2:ℝ)^(m+5) := by
  apply (probability hm cen s _).trans
  apply add_le_add (outside_probability cen s q hq hx hy)
  have coreBound:=HullProbe.core_probability m hm
  change 1-1/(2:ℝ)^(m+5)≤standardPair.real {y:Point | ((10*(m:ℝ),10*(m:ℝ)^2):Point)+y∈core m} at coreBound
  linarith

theorem below_threshold {m : ℕ} (hm:0<m) (cen : Fin m→Point) (s : Fin m→ℝ)
    (hx:∀i,|(cen i).1-(middle m i).1| + |s i| * (((2*m+6:ℕ):ℝ)+2) ≤ 1/(m+1:ℝ))
    (hy:∀i,|(cen i).2-(middle m i).2| + |s i| * (((2*m+6:ℕ):ℝ)+2) ≤ 1) :
    ((Measure.pi (fun _ : Fin m=>standardPair)).prod standardPair).real
      (other cen s (10*m,10*(m:ℝ)^2)) < 1/(2:ℝ)^(m+4) := by
  apply lt_of_le_of_lt (budget (q:=2*m+6) hm (by omega) cen s hx hy)
  have bound : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  rw [show 2*m+6=m+(m+6) by omega,pow_add,pow_add,pow_add,pow_add]
  norm_num
  have hp : 0<(2:ℝ)^m := by positivity
  field_simp
  linarith only [bound,hp]

end MostLikelyDelaunay.HullNoncanonical
