-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.TieContinuity
import MostLikelyDelaunay.GeometryNeighborhood

namespace MostLikelyDelaunay.TieWitness
open MeasureTheory ProbabilityTheory Set Filter LineDensity GaussianShift
open scoped ENNReal Topology

private theorem translated {n} (w : Vector n) :
    joint w 1 = (base n).map (fun x : Vector n => x+w) := by
  have eqn := Measure.pi_map_pi (μ:=fun _ : Fin n=>gaussianReal 0 1)
    (f:=fun i (x : ℝ)=> x+w i) (fun _=>(measurable_id.add_const _).aemeasurable)
  simp_rw [gaussianReal_map_add_const,zero_add] at eqn
  exact eqn.symm

private theorem ball_half (n : ℕ) : ∃ R : ℕ, 1/2 < (base n).real (Metric.ball 0 (R:ℝ)) := by
  have mono : Monotone (fun k : ℕ => Metric.ball (0 : Vector n) (k:ℝ)) :=
    fun _ _ h=>Metric.ball_subset_ball (by exact_mod_cast h)
  have full := tendsto_measure_iUnion_atTop (μ:=base n) mono
  rw [Metric.iUnion_ball_nat,measure_univ] at full
  have realLimit := (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞)≠⊤)).comp full
  exact (realLimit.eventually_const_lt (show 1/2 < ENNReal.toReal 1 by norm_num)).exists

theorem majority {n} {S : Set (Vector n)} (meas : MeasurableSet S) {a : Vector n} (inside : S ∈ 𝓝 a)
    (cone : ∀ k : ℝ, 0<k → ∀ x∈S, k • x ∈ S) :
    ∃ w : Vector n, 1/2 < (joint w 1).real S := by
  obtain ⟨δ,dp,sub⟩ := Metric.mem_nhds_iff.mp inside
  obtain ⟨R,mass⟩ := ball_half n
  let k : ℝ := ((R:ℝ)+1)/δ
  have kp : 0<k := div_pos (by positivity) dp
  have size : (R:ℝ)<k*δ := by dsimp [k];field_simp;linarith
  refine ⟨k • a, mass.trans_le ?_⟩
  rw [translated,measureReal_def (μ:=Measure.map _ _) (s:=S),Measure.map_apply (show Measurable (fun z : Vector n=>z+k • a) by fun_prop) meas]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have bound : ‖x‖<(R:ℝ) := by simpa [Metric.mem_ball,dist_zero_right] using hx
  have inner : k⁻¹ • x + a ∈ Metric.ball a δ := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr kp)]
    rw [inv_mul_eq_div,div_lt_iff₀ kp]
    linarith
  have out := cone k kp _ (sub inner)
  simpa [smul_add,smul_smul,kp.ne'] using out

open TypeClassifier StabilityFaces StabilityGeneric Reduction IncirclePolynomial

def sites {n} (x : Vector (n+n)) (i : Fin n) : Point := (x (Fin.castAdd n i),x (Fin.natAdd n i))
def event {n} (T : Faces n) : Set (Vector (n+n)) := {x | classify (sites x)=some T}

theorem measurable_event {n} (T : Faces n) : MeasurableSet (event T) := by
  let : MeasurableSpace (Option (Faces n)) := ⊤
  let : MeasurableSingletonClass (Option (Faces n)) := ⟨fun _=>trivial⟩
  exact (TypeClassifier.measurable.comp (Measurable.of_eval fun _=>(measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    (measurableSet_singleton (some T))

def Realizes {n} (T : Faces n) := ∃ a : Vector (n+n), NoCollinear (sites a) ∧
    NoCocircular (sites a) ∧ classify (sites a)=some T

theorem separates {n} {T U : Faces n} (r : Realizes T) (ne : T≠U) :
    ∃ w : Vector (n+n), (joint w 1).real (event T) ≠ (joint w 1).real (event U) := by
  obtain ⟨a,col,circ,read⟩ := r
  have cont : Continuous (sites (n:=n)) := continuous_pi fun i=>(continuous_apply _).prodMk (continuous_apply _)
  have inside : event T ∈ 𝓝 a := by
    exact cont.continuousAt (by
      filter_upwards [GeometryNeighborhood.neighborhood _ col circ] with q h
      exact h.trans read : {q | classify q=some T} ∈ 𝓝 (sites a))
  have cone (k : ℝ) (kp : 0<k) (x : Vector (n+n)) (hx : x∈event T) : k • x ∈ event T := by
    have eqn := GaussianFourEvent.classifier_frame (sites x) kp.ne' (0,0)
    have converted : (fun i=> (k*(sites x i).1+0,k*(sites x i).2+0))=sites (k • x) := by funext i; simp [sites]
    change classify (fun i=> (k*(sites x i).1+0,k*(sites x i).2+0))=_ at eqn
    exact (converted ▸ eqn).trans hx
  obtain ⟨w,win⟩ := majority (measurable_event T) inside cone
  have subset : event U ⊆ (event T)ᶜ := by
    intro x hu ht
    exact ne (Option.some.inj (ht.symm.trans hu))
  let : IsProbabilityMeasure (joint w 1) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have diff := measureReal_mono (μ:=joint w 1) subset
  rw [probReal_compl_eq_one_sub (measurable_event T)] at diff
  exact ⟨w,by linarith⟩

end MostLikelyDelaunay.TieWitness
