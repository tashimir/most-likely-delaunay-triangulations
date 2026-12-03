-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.MomentBridge
import MostLikelyDelaunay.ProbabilityLayout

namespace MostLikelyDelaunay.MomentWeights
open MeasureTheory Filter MomentResponse MomentBridge
open DecisionCell DyadicScales CandidateScales WeightInstances
open scoped Topology

noncomputable def t (n : ℕ) := scale (n+2)

theorem pos (n : ℕ) : 0<t n := scale_pos _
theorem small (n : ℕ) : t n≤1/4 := by
  have h := scale_antitone (show 2≤n+2 by omega)
  exact h.trans_eq (by norm_num [scale])
theorem zero_limit : Tendsto t atTop (𝓝 0) := by
  have h : Tendsto scale atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact h.comp (tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun n hn => by change N≤n+2; omega)

private theorem a_lim (shape : Shape) : Tendsto (fun n => wa shape (t n)) atTop (𝓝 1) := by
  have h : ContinuousAt (wa shape) 0 := by cases shape <;> unfold wa <;> fun_prop (disch:=norm_num)
  cases shape <;> simpa [wa,Function.comp_def] using h.tendsto.comp zero_limit

private theorem b_lim : Tendsto (fun n => wb (t n)) atTop (𝓝 0) := by
  have h : ContinuousAt wb 0 := by unfold wb; fun_prop (disch:=norm_num)
  simpa [wb, Function.comp_def] using h.tendsto.comp zero_limit

private theorem c_lim (shape : Shape) : Tendsto (fun n => wc shape (t n)) atTop (𝓝 0) := by
  have h : ContinuousAt (wc shape) 0 := by cases shape <;> unfold wc <;> fun_prop (disch:=norm_num)
  cases shape <;> simpa [wc,Function.comp_def] using h.tendsto.comp zero_limit

private theorem rb_lim : Tendsto (fun n => wb (t n)/t n) atTop (𝓝 1) := by
  let f := fun x : ℝ => (1-x)/(1+x^2)
  have h : ContinuousAt f 0 := by dsimp [f];fun_prop (disch:=norm_num)
  have H : Tendsto (fun n=>f (t n)) atTop (𝓝 1) := by simpa [f,Function.comp_def] using h.tendsto.comp zero_limit
  exact H.congr (fun n=>by dsimp [f,wb]; field_simp [(pos n).ne'])

private theorem rc_lim : Tendsto (fun n => wc .corner (t n)/t n) atTop (𝓝 1) := by
  let f := fun x : ℝ => (1+x)/(1+x^2)
  have h : ContinuousAt f 0 := by dsimp [f];fun_prop (disch:=norm_num)
  have H : Tendsto (fun n=>f (t n)) atTop (𝓝 1) := by simpa [f,Function.comp_def] using h.tendsto.comp zero_limit
  exact H.congr (fun n=>by dsimp [f,wc]; field_simp [(pos n).ne'])

private noncomputable def C : Path t :=
  ⟨_,_,_,a_lim .corner,b_lim,rc_lim,
    fun n=>lt_of_lt_of_le (half_pos (pos n)) (coefficient_bounds .corner (pos n) (small n)).2.2.2.1,
    fun n=>(coefficient_bounds .corner (pos n) (small n)).2.2.2.2⟩
private noncomputable def B : Path t :=
  ⟨_,_,_,a_lim .corner,by simpa using (c_lim .corner).neg,rb_lim,
    fun n=>lt_of_lt_of_le (half_pos (pos n)) (coefficient_bounds .corner (pos n) (small n)).2.1,
    fun n=>(coefficient_bounds .corner (pos n) (small n)).2.2.1⟩

theorem weight_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ) (V : Integrable (fun y : ℝ => y^2) μ) :
    Tendsto (fun n => interaction μ (Probability.coeff (t n) (t n))/(t n)^2)
      atTop (𝓝 (4*(∫ u,g u ∂μ)^2*(∫ y : ℝ,y^2 ∂μ))) := by
  have H := MomentBridge.limit μ gm h0 cap hlaw symm V pos zero_limit C
  have res := (H B).min (H C)
  rw [min_self] at res
  apply res.congr
  intro n
  exact min_div_div_right (sq_nonneg (t n)) _ _

noncomputable def fieldMass (μ : Measure ℝ) (x lam : ℝ) :=
  2*(affineLaw μ (wa .straight x) (wb x) (wc .straight x)).real (Set.Ioc 0 lam)

theorem field_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x))) {k : ℝ} (hk : 0<k) :
    Tendsto (fun n=>fieldMass μ (t n) (k*(t n)^2)/(t n)^2) atTop (𝓝 (2*(∫ u,g u ∂μ)*k)) := by
  have h := slope_limit μ gm h0 cap hlaw _ _ _ (fun n=>k*(t n)^2) (a_lim .straight) b_lim
    (c_lim .straight) (by simpa using (zero_limit.pow 2).const_mul k)
    (fun n=>mul_pos hk (sq_pos_of_pos (pos n)))
  convert (h.const_mul 2).mul_const k using 1
  funext n
  dsimp [fieldMass]
  field_simp [hk.ne',(pos n).ne']

end MostLikelyDelaunay.MomentWeights
