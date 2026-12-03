-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianShift
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

namespace MostLikelyDelaunay.TieSets
open MeasureTheory ProbabilityTheory Filter LinePath LineDensity GaussianShift Set
open scoped ENNReal Topology

def along {n} (a d : Vector n) (t : ℝ) : Vector n := fun i => a i+t*d i

private theorem score_integrable {n} (a d : Vector n) (t : ℝ) :
    Integrable (fun x=>Real.exp (t*scalar d x)) (joint a 1) := by
  have eqn (x : Vector n) : Real.exp (t*scalar d x)=∏ i,Real.exp ((t*d i)*x i) := by
    simp only [scalar,Finset.mul_sum,mul_assoc,Real.exp_sum]
  simp only [eqn]
  exact Integrable.fintype_prod (fun i=>integrable_exp_mul_gaussianReal _)

private theorem translated {n} (a d : Vector n) (t : ℝ) :
    joint (along a d t) 1=(joint a 1).withDensity
      (fun x => ENNReal.ofReal (Real.exp (t*scalar d x-(energy (along a d t)-energy a)/2))) := by
  have m₁ : Measurable (tilt a) := by unfold tilt scalar; fun_prop
  have m₂ : Measurable (fun x=>Real.exp (t*scalar d x-(energy (along a d t)-energy a)/2)) := by
    unfold scalar;fun_prop
  rw [shifted_law,shifted_law a,←withDensity_mul _ m₁.ennreal_ofReal m₂.ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  unfold tilt
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [←Real.exp_add]
  congr 2
  have dot : scalar (along a d t) x=scalar a x+t*scalar d x := by
    simp [scalar,along,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [dot]
  ring

theorem along_probability {n} (a d : Vector n) {S : Set (Vector n)} (hS : MeasurableSet S) (t : ℝ) :
    (joint (along a d t) 1).real S = Real.exp (-(energy (along a d t)-energy a)/2) *
       mgf (scalar d) ((joint a 1).restrict S) t := by
  let factor := Real.exp (-(energy (along a d t)-energy a)/2)
  have exp_id (x : Vector n) : Real.exp (t*scalar d x-(energy (along a d t)-energy a)/2)=
      factor*Real.exp (t*scalar d x) := by dsimp [factor];rw [←Real.exp_add];congr 1;ring
  have integ := ((score_integrable a d t).const_mul factor).restrict (s:=S)
  rw [translated,measureReal_def,withDensity_apply _ hS]
  simp_rw [exp_id]
  rw [←ofReal_integral_eq_lintegral_ofReal integ
    (Eventually.of_forall fun x=>mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x=>mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_const_mul]
  rfl

theorem analytic_mgf {n} (a d : Vector n) (S : Set (Vector n)) :
    AnalyticOnNhd ℝ (mgf (scalar d) ((joint a 1).restrict S)) Set.univ := by
  have all : integrableExpSet (scalar d) ((joint a 1).restrict S)=Set.univ :=
    Set.eq_univ_of_forall (fun t=>(score_integrable a d t).restrict)
  simpa only [all,interior_univ] using
    (analyticOnNhd_mgf (X:=scalar d) (μ:=(joint a 1).restrict S))

theorem empty_interior {n} {S T : Set (Vector n)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (w : Vector n) (sep : (joint w 1).real S≠(joint w 1).real T) :
    interior {a : Vector n | (joint a 1).real S=(joint a 1).real T}=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  let d : Vector n := fun i=>w i-a i
  have cont : Continuous (along a d) := continuous_pi fun i=>continuous_const.add (continuous_id.mul_const (d i))
  have near : ∀ᶠ t : ℝ in 𝓝 0, (joint (along a d t) 1).real S=(joint (along a d t) 1).real T := by
    have mem : {b : Vector n | (joint b 1).real S=(joint b 1).real T} ∈ 𝓝 (along a d 0) := by
      apply mem_interior_iff_mem_nhds.mp
      rw [show along a d 0=a by funext i; simp [along]]
      exact ha
    exact (cont.continuousAt (x:=0)) mem
  have coinc : mgf (scalar d) ((joint a 1).restrict S) =ᶠ[𝓝 0]
      mgf (scalar d) ((joint a 1).restrict T) := by
    filter_upwards [near] with t eqn
    rw [along_probability _ _ hs,along_probability _ _ ht] at eqn
    exact mul_left_cancel₀ (Real.exp_ne_zero _) eqn
  have glob := (analytic_mgf a d S).eqOn_of_preconnected_of_eventuallyEq
    (analytic_mgf a d T) isPreconnected_univ (Set.mem_univ (0:ℝ)) coinc
  have eqn := glob (Set.mem_univ (1:ℝ))
  apply sep
  have atOne : along a d 1=w := by funext i; simp [along,d]
  rw [←atOne,along_probability _ _ hs,along_probability _ _ ht,eqn]

end MostLikelyDelaunay.TieSets
