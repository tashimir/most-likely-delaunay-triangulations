-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.HistogramBound

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.HistogramRecovery

open HistogramBound

variable {T Ω : Type*} [Fintype T] [DecidableEq T]
variable [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace Ω]

omit [DecidableEq T] in

theorem event_probability {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Fin n → Ω → T) (hm : ∀ i, Measurable (f i)) (ind : iIndepFun f μ)
    (p : T → ℝ) (law : ∀ i t, μ.real (f i ⁻¹' {t})=p t)
    (A : (Fin n → T) → Prop) [DecidablePred A] :
    μ.real {ω | A (fun i => f i ω)} = ∑ x : Fin n → T, if A x then ∏ i, p (x i) else 0 := by
  classical
  let sample (ω : Ω) (i : Fin n) := f i ω
  have meas : Measurable sample := Measurable.of_eval hm
  let F := Finset.univ.filter A
  have atoms (x : Fin n → T) : μ.real (sample ⁻¹' {x})=∏ i, p (x i) := by
    have h := ind.measure_inter_preimage_eq_mul Finset.univ (sets:=fun i => {x i})
      (fun _ _ => measurableSet_singleton _)
    have eqn : (⋂ i ∈ (Finset.univ : Finset (Fin n)), f i ⁻¹' {x i})=sample ⁻¹' {x} := by
      ext z
      simp only [Set.mem_iInter,Finset.mem_univ,true_implies,Set.mem_preimage,Set.mem_singleton_iff]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [eqn] at h
    simpa only [measureReal_def,ENNReal.toReal_prod] using
      (congrArg ENNReal.toReal h).trans (by simp only [ENNReal.toReal_prod,←measureReal_def,law])
  have ev : {ω | A (fun i => f i ω)}=sample ⁻¹' (↑F : Set (Fin n → T)) := by
    ext ω; simp [F,sample]
  rw [ev,←sum_measureReal_preimage_singleton F (fun y _ => meas (measurableSet_singleton y))]
  simp only [atoms,F,Finset.sum_filter]

theorem failure_probability {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Fin n → Ω → T) (hm : ∀ i, Measurable (f i)) (ind : iIndepFun f μ)
    (p : T → ℝ) (law : ∀ i t, μ.real (f i ⁻¹' {t})=p t)
    (pos : ∀ t, 0≤p t) (total : ∑ t, p t=1) (w : T) {g : ℝ} (hg : 0<g)
    (gap : ∀ t, t≠w → p t≤(1-g)*p w) :
    μ.real {ω | ∃ t, t≠w ∧ beats (fun i => f i ω) w t} ≤
      Fintype.card T * Real.exp (-(n:ℝ)*(p w*g^2/4)) := by
  classical
  let F := Finset.univ.erase w
  let bad (t : T) := {ω | beats (fun i => f i ω) w t}
  have event : {ω | ∃ t, t≠w ∧ beats (fun i => f i ω) w t}=⋃ t ∈ F, bad t := by
    ext ω; simp [F,bad]
  rw [event]
  apply (measureReal_biUnion_finset_le ..).trans
  have sum : (∑ t∈F, μ.real (bad t)) ≤ ∑ _t∈F, Real.exp (-(n:ℝ)*(p w*g^2/4)) := by
    apply Finset.sum_le_sum
    intro t ht
    have ne := (Finset.mem_erase.mp ht).1
    rw [show μ.real (bad t)=_ from event_probability μ f hm ind p law (fun x => beats x w t)]
    exact competitor p pos total w t ne hg (gap t ne)
  apply sum.trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast Finset.card_le_univ F

theorem empirical_mode_recovery {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Fin n → Ω → T) (hm : ∀ i, Measurable (f i)) (ind : iIndepFun f μ)
    (p : T → ℝ) (law : ∀ i t, μ.real (f i ⁻¹' {t})=p t)
    (pos : ∀ t, 0≤p t) (total : ∑ t, p t=1) (w : T) {g δ : ℝ}
    (pw : 0<p w) (hg : 0<g) (hd : 0<δ) (hd' : δ≤1)
    (gap : ∀ t, t≠w → p t≤(1-g)*p w)
    (size : 20/(p w*g^2)*Real.log (2*Fintype.card T/δ) ≤ n) :
    1-δ ≤ μ.real {ω | ∀ t, t≠w → count (fun i => f i ω) t < count (fun i => f i ω) w} := by
  classical
  let F : Set Ω := {ω | ∃ t,t≠w ∧ beats (fun i => f i ω) w t}
  let S (ω : Ω) (i : Fin n) := f i ω
  have meas : Measurable S := Measurable.of_eval hm
  have mF : MeasurableSet F := meas (Set.toFinite {x : Fin n → T | ∃ t,t≠w ∧ beats x w t}).measurableSet
  have eqn : {ω | ∀ t, t≠w → count (fun i => f i ω) t < count (fun i => f i ω) w}=Fᶜ := by
    ext ω; simp [F,beats]
  rw [eqn,probReal_compl_eq_one_sub mF]
  have h := failure_probability μ f hm ind p law pos total w hg gap
  have card : 1≤(Fintype.card T:ℝ) := by
    have : Nonempty T := ⟨w⟩
    exact_mod_cast Fintype.card_pos (α:=T)
  have den : 0 < p w*g^2 := by positivity
  have lc : 0≤Real.log (2*Fintype.card T/δ) := Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith))
  have many := mul_le_mul_of_nonneg_right size den.le
  have scale : 20/(p w*g^2)*Real.log (2*Fintype.card T/δ)*(p w*g^2)=20*Real.log (2*Fintype.card T/δ) := by field_simp
  rw [scale] at many
  have ex : -(n:ℝ)*(p w*g^2/4)≤ -Real.log (2*Fintype.card T/δ) := by linarith only [many,lc]
  have denom : (0:ℝ)<2*Fintype.card T/δ := by positivity
  have small := Real.exp_le_exp.mpr ex
  rw [Real.exp_neg,Real.exp_log denom] at small
  have product := mul_le_mul_of_nonneg_left small (le_trans (by norm_num : (0:ℝ)≤1) card)
  have hcard : (Fintype.card T : ℝ)≠0 := by linarith
  have clean : (Fintype.card T:ℝ)*(2*Fintype.card T/δ)⁻¹=δ/2 := by field_simp
  rw [clean] at product
  change μ.real F ≤ _ at h
  linarith

end MostLikelyDelaunay.HistogramRecovery
