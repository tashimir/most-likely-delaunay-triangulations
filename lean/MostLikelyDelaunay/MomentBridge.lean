-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.MomentResponse

namespace MostLikelyDelaunay.MomentBridge
open MeasureTheory Filter MomentResponse WeightInstances CycleCoefficient
open scoped Topology ENNReal

structure Path (t : ℕ → ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  c : ℕ → ℝ
  ha : Tendsto a atTop (𝓝 1)
  hb : Tendsto b atTop (𝓝 0)
  ratio : Tendsto (fun n => c n/t n) atTop (𝓝 1)
  pos : ∀ n, 0<c n
  bound : ∀ n, c n≤2*t n

noncomputable def response (μ : Measure ℝ) {t : ℕ → ℝ} (P : Path t) (n : ℕ) (y : ℝ) :=
  (below μ (P.a n) (P.b n) (P.c n*|y|)-1/2)/t n

theorem pointwise (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {t : ℕ → ℝ} (tp : ∀ n, 0<t n) (tz : Tendsto t atTop (𝓝 0)) (P : Path t) (y : ℝ) :
    Tendsto (fun n => response μ P n y) atTop (𝓝 ((∫ u,g u ∂μ)*|y|)) := by
  have iden (n : ℕ) := centered μ symm (P.a n) (P.b n)
    (affine_domination μ gm h0 cap hlaw _ _ _) (mul_nonneg (P.pos n).le (abs_nonneg y))
  by_cases z : y=0
  · subst y
    have eq0 (n : ℕ) : response μ P n 0=0 := by
      rw [response,iden]
      simp
    simp only [eq0,abs_zero,mul_zero]
    exact tendsto_const_nhds
  have hy := abs_pos.mpr z
  have cy : Tendsto (fun n=>P.c n*|y|) atTop (𝓝 0) := by
    have h := (P.ratio.mul tz).mul_const |y|
    simpa only [zero_mul,mul_zero,one_mul,Pi.mul_apply,div_mul_cancel₀ _ (tp _).ne'] using h
  have h := slope_limit μ gm h0 cap hlaw P.a P.b (fun _=>0) (fun n=>P.c n*|y|) P.ha P.hb
    tendsto_const_nhds cy (fun n=>mul_pos (P.pos n) hy)
  have combined := h.mul (P.ratio.mul_const |y|)
  simpa only [one_mul] using combined.congr (fun n => by
    change _ = (below μ (P.a n) (P.b n) (P.c n*|y|)-1/2)/t n
    rw [iden n]
    field_simp [(P.pos n).ne',hy.ne'])

theorem bounded (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {t : ℕ → ℝ} (tp : ∀ n, 0<t n) (P : Path t) (n : ℕ) (y : ℝ) :
    ‖response μ P n y‖ ≤ (2*G)*|y| := by
  let ν := affineLaw μ (P.a n) (P.b n) 0
  let x := P.c n*|y|
  have hx : 0≤x := mul_nonneg (P.pos n).le (abs_nonneg y)
  have dom := affine_domination μ gm h0 cap hlaw (P.a n) (P.b n) 0
  have g0 := (h0 0).trans (cap 0)
  have area := dom (Set.Ioc 0 x)
  rw [Measure.smul_apply,smul_eq_mul,Real.volume_Ioc,sub_zero,←ENNReal.ofReal_mul g0] at area
  have b : ν.real (Set.Ioc 0 x)≤G*x := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal (mul_nonneg g0 hx)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top area
  rw [response,centered μ symm (P.a n) (P.b n) dom hx,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg measureReal_nonneg (tp n).le)]
  apply (div_le_iff₀ (tp n)).2
  calc
    _ ≤ G*(P.c n*|y|) := b
    _ ≤ G*((2*t n)*|y|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (P.bound n) (abs_nonneg y)) g0
    _ = _ := by ring

theorem limit (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ) (V : Integrable (fun y : ℝ => y^2) μ)
    {t : ℕ → ℝ} (tp : ∀ n, 0<t n) (tz : Tendsto t atTop (𝓝 0)) (P Q : Path t) :
    Tendsto (fun n => BridgeWeights.weight μ (P.a n) (P.b n) (P.c n) (Q.a n) (Q.b n) (Q.c n)/(t n)^2)
      atTop (𝓝 (4*(∫ u,g u ∂μ)^2*(∫ y : ℝ,y^2 ∂μ))) := by
  let J := ∫ u,g u ∂μ
  have meas (S : Path t) (n : ℕ) : Measurable (response μ S n) :=
    (((CycleWeights.below_monotone μ _ _).measurable.comp (by fun_prop)).sub_const _).div_const _
  have hb := bounded μ gm h0 cap hlaw symm tp
  have hp := pointwise μ gm h0 cap hlaw symm tp tz
  have H := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F := fun n y => response μ P n y * response μ Q n y)
    (f := fun y => J^2*y^2) (fun y : ℝ => (2*G)^2*y^2)
    (fun n => ((meas _ n).mul (meas _ n)).aestronglyMeasurable)
    (V.const_mul _) (fun n => Eventually.of_forall fun y => by
      rw [norm_mul,←sq_abs y,mul_pow]
      nlinarith only [mul_le_mul (hb P n y) (hb Q n y) (norm_nonneg _) ((norm_nonneg _).trans (hb P n y))])
    (Eventually.of_forall fun y => by
      simpa only [←sq,mul_pow,sq_abs] using (hp P y).mul (hp Q y))
  have integrals (n : ℕ) :
      (∫ y, response μ P n y * response μ Q n y ∂μ) =
        (∫ y, (below μ (P.a n) (P.b n) (P.c n*|y|)-1/2) *
              (below μ (Q.a n) (Q.b n) (Q.c n*|y|)-1/2) ∂μ) / (t n)^2 := by
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards with y
    simp only [response,pow_two,div_mul_div_comm]
  rw [integral_const_mul] at H
  convert H.const_mul 4 using 1
  · funext n
    rw [integrals,BridgeWeights.weight]
    ring
  · congr 1
    ring

end MostLikelyDelaunay.MomentBridge
