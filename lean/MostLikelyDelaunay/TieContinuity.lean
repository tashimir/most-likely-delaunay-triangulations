-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.TieSets

namespace MostLikelyDelaunay.TieContinuity
open MeasureTheory ProbabilityTheory Filter LinePath LineDensity GaussianShift Set
open scoped ENNReal Topology

private theorem bound_int {n} (a : Vector n) :
    Integrable (fun x : Vector n => ∏ i, (Real.exp ((|a i|+1)*x i) + Real.exp (-((|a i|+1))*x i))) (base n) :=
  Integrable.fintype_prod fun _ => (integrable_exp_mul_gaussianReal _).add (integrable_exp_mul_gaussianReal _)

private theorem tilt_bound {n} (a b x : Vector n) (h : ∀ i, abs (b i) < abs (a i) + 1) :
    ‖tilt b x‖ ≤ ∏ i, (Real.exp ((|a i|+1)*x i) + Real.exp (-((|a i|+1))*x i)) := by
  have en : 0≤energy b := Finset.sum_nonneg fun i _=>sq_nonneg (b i)
  unfold tilt
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (Real.exp_le_exp.mpr (show scalar b x-energy b/2 ≤ scalar b x by linarith)).trans
  rw [scalar,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _=>(Real.exp_pos _).le)
  intro i _
  obtain ⟨lo,hi⟩ := abs_lt.mp (h i)
  rcases le_total 0 (x i) with pos|neg
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi.le pos)).trans (by linarith [Real.exp_pos (-((|a i|+1))*x i)])
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right lo.le neg)).trans (by linarith [Real.exp_pos ((|a i|+1)*x i)])

private theorem meas {n} (a : Vector n) : Measurable (tilt a) := by unfold tilt scalar; fun_prop

theorem continuous_event {n} {S : Set (Vector n)} (hs : MeasurableSet S) :
    Continuous (fun a : Vector n => (joint a 1).real S) := by
  have form (a : Vector n) : (joint a 1).real S = ∫ x in S, tilt a x ∂(base n) := by
    rw [shifted_law,measureReal_def,withDensity_apply _ hs]
    have integ := (bound_int a).mono' (meas a).aestronglyMeasurable
      (Eventually.of_forall fun x => tilt_bound a a x (fun i => by linarith))
    rw [←ofReal_integral_eq_lintegral_ofReal integ.restrict (Eventually.of_forall fun x=>(Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg (f:=tilt a) fun x=>(Real.exp_pos _).le)]
  simp_rw [form]
  apply continuous_iff_continuousAt.mpr
  intro a
  apply continuousAt_of_dominated (bound:=fun x : Vector n => ∏ i, (Real.exp ((|a i|+1)*x i) + Real.exp (-((|a i|+1))*x i)))
  · exact Eventually.of_forall fun b=>(meas b).aestronglyMeasurable
  · have close : ∀ᶠ b : Vector n in 𝓝 a, ∀ i, abs (b i) < abs (a i) + 1 := by
      apply Filter.eventually_all.mpr
      intro i
      exact ((continuous_apply i).abs.continuousAt).eventually_lt continuousAt_const (by linarith)
    filter_upwards [close] with b hb
    exact Eventually.of_forall fun x=>tilt_bound a b x hb
  · exact (bound_int a).restrict
  · exact Eventually.of_forall fun x=>by unfold tilt scalar energy; fun_prop

theorem separated_open_dense {n} {S T : Set (Vector n)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (w : Vector n) (hw : (joint w 1).real S≠(joint w 1).real T) :
    IsOpen {a : Vector n | (joint a 1).real S ≠ (joint a 1).real T} ∧
    Dense {a : Vector n | (joint a 1).real S ≠ (joint a 1).real T} := by
  refine ⟨isOpen_ne_fun (continuous_event hs) (continuous_event ht),?_⟩
  exact interior_eq_empty_iff_dense_compl.mp (TieSets.empty_interior hs ht w hw)

end MostLikelyDelaunay.TieContinuity
