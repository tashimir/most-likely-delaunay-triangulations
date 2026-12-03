-- Supports "Combinatorial proof of the sign-correlation expansion" in the paper.
import MostLikelyDelaunay.CycleCoefficient
import MostLikelyDelaunay.CycleWeights
import MostLikelyDelaunay.LocalDensityResponse
import MostLikelyDelaunay.PointwiseMajorants

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.BridgeWeights

open BlockLaw CycleCoefficient LocalMeans

private noncomputable def chi (μ : Measure ℝ) (x : ℝ) : ℝ := 2*cdf μ x - 1

private theorem measurable_chi (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (chi μ) :=
  (measurable_const.mul (measurable_cdf μ)).sub measurable_const

private theorem norm_chi (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : ‖chi μ x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  unfold chi
  obtain ⟨h₁,h₂⟩ := cdf_mem_unit μ x
  constructor <;> linarith

private theorem int_unit {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f ν :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

private theorem unit_below (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a b y : ℝ) : (∫ r : ℝ × ℝ, chi μ (a*r.1+y+b*r.2) ∂μ.prod μ) =
      2 * (below μ a b y - 1/2) := by
  let f := fun r : ℝ × ℝ => cdf μ (a*r.1+y+b*r.2)
  have hf : Integrable f (μ.prod μ) := by
    apply int_unit _ ((measurable_cdf μ).comp (by fun_prop))
    intro r
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (cdf_mem_unit μ _).1] using (cdf_mem_unit μ (a*r.1+y+b*r.2)).2
  change (∫ r, 2*f r - 1 ∂μ.prod μ) = _
  rw [integral_sub (hf.const_mul 2) (integrable_const _), integral_const_mul, integral_const]
  rw [below_eq_average]
  simp [f]
  ring

private noncomputable def bridgeAt (μ : Measure ℝ) (a e f : ℝ) (v : ℝ × ℝ) : ℝ :=
  ∫ u, chi μ (a*u + e*v.1 + f*v.2) ∂μ

private theorem measurable_bridgeAt (μ : Measure ℝ) [IsProbabilityMeasure μ] (a e f : ℝ) :
    Measurable (bridgeAt μ a e f) :=
  (show Measurable (fun x : (ℝ × ℝ) × ℝ => chi μ (a*x.2 + e*x.1.1 + f*x.1.2)) from
    (measurable_chi μ).comp (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_bridgeAt (μ : Measure ℝ) [IsProbabilityMeasure μ] (a e f : ℝ) (v : ℝ × ℝ) :
    ‖bridgeAt μ a e f v‖ ≤ 1 := by
  simpa [bridgeAt] using
    (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun u => norm_chi μ (a*u+e*v.1+f*v.2)))

private theorem int_other_end (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a e f v : ℝ) : (∫ w, bridgeAt μ a e f (v,w) ∂μ) = 2*(below μ a f (e*v)-1/2) := by
  let k := fun r : ℝ × ℝ => chi μ (a*r.1+e*v+f*r.2)
  have hk : Integrable k (μ.prod μ) := int_unit _ ((measurable_chi μ).comp (by fun_prop)) (fun _ => norm_chi μ _)
  calc
    _ = ∫ r, k r ∂μ.prod μ := (integral_prod_symm k hk).symm
    _ = _ := unit_below μ a f (e*v)

private theorem two_evals {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] {q r : ι}
    (hne : q ≠ r) : MeasurePreserving (fun z : ι → ℝ => (z q,z r)) (Measure.pi fun _ : ι => μ) (μ.prod μ) := by
  have hi := iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ (y : ℝ) => y) (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply q).prodMk (measurable_pi_apply r), ?_⟩
  have h := (hi.indepFun hne).map_prod_eq_prod_map_map (measurable_pi_apply q).aemeasurable (measurable_pi_apply r).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : ι => μ) _).map_eq] using h

private noncomputable def kernel (μ : Measure ℝ) (a b c ax e f : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  chi μ (a*z.1.1 + c*z.2.1 + b*z.1.2) * bridgeAt μ ax e f z.2

private theorem meas_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c ax e f : ℝ) :
    Measurable (kernel μ a b c ax e f) :=
  ((measurable_chi μ).comp (by fun_prop)).mul ((measurable_bridgeAt μ ax e f).comp measurable_snd)

private theorem kernel_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a b c ax e f : ℝ) :
    (∫ z, kernel μ a b c ax e f z ∂(μ.prod μ).prod (μ.prod μ)) =
      4 * ∫ v, (below μ a b (c*v)-1/2) * (below μ ax f (e*v)-1/2) ∂μ := by
  have hk : Integrable (kernel μ a b c ax e f) ((μ.prod μ).prod (μ.prod μ)) := by
    apply int_unit _ (meas_kernel μ a b c ax e f)
    intro z
    rw [kernel,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_bridgeAt μ ax e f z.2)).trans (norm_chi μ _)
  let t := fun z : ℝ × ℝ => 2*(below μ a b (c*z.1)-1/2) * bridgeAt μ ax e f z
  have it : Integrable t (μ.prod μ) := by
    have h := hk.integral_prod_right
    convert h using 1
    funext z
    dsimp only [t,kernel]
    rw [integral_mul_const,unit_below]
  rw [integral_prod_symm _ hk]
  change (∫ v, (∫ u : ℝ × ℝ, chi μ (a*u.1+c*v.1+b*u.2)*bridgeAt μ ax e f v ∂μ.prod μ) ∂μ.prod μ) = _
  simp_rw [integral_mul_const,unit_below]
  change (∫ z, t z ∂μ.prod μ) = _
  rw [integral_prod _ it, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [t]
  rw [integral_const_mul,int_other_end]
  ring

theorem correlation_signed {ι β : Type*} [Fintype ι] [Fintype β] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (g : CellTests.LinearCycle ι)
    (h : Bridges ι β) (x : β) (q r : ι) (e f : ℝ)
    (hqp : q ≠ g.predecessor q) (hqr : q ≠ r) (hθ : g.field q = 0)
    (horient : ∀ v : ι → ℝ, h.b x*v (h.left x) - h.c x*v (h.right x) = e*v q + f*v r) :
    (∫ y, raw g h {q} {x} y ∂(sharedLaw μ).prod (privateLaw μ)) =
      4 * ∫ v, (below μ (g.a q) (g.b q) (g.c q*v)-1/2) * (below μ (h.a x) f (e*v)-1/2) ∂μ := by
  let pr := fun z : Shared ι => ((z.1 q,z.1 (g.predecessor q)),(z.2 q,z.2 r))
  let K := kernel μ (g.a q) (g.b q) (g.c q) (h.a x) e f
  have hpr : MeasurePreserving pr (sharedLaw μ) ((μ.prod μ).prod (μ.prod μ)) :=
    (two_evals μ hqp).prod (two_evals μ hqr)
  rw [moment_eq_responses]
  calc
    _ = ∫ z, K (pr z) ∂sharedLaw μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [responses,Finset.prod_singleton,level,hθ,add_zero]
      dsimp [K,kernel,pr,chi]
      rw [PointwiseMajorants.response_eq_integral_cdf]
      have hh := horient z.2
      have hc : g.a q*z.1 q + g.b q*z.1 (g.predecessor q) + g.c q*z.2 q =
          g.a q*z.1 q + g.c q*z.2 q + g.b q*z.1 (g.predecessor q) := by ring
      rw [hc]
      congr 1
      unfold bridgeAt chi
      apply integral_congr_ae
      filter_upwards with u
      rw [show h.a x*u+h.b x*z.2 (h.left x)-h.c x*z.2 (h.right x) =
        h.a x*u+e*z.2 q+f*z.2 r by linarith only [hh]]
    _ = ∫ z, K z ∂(μ.prod μ).prod (μ.prod μ) := by
      rw [← hpr.map_eq, integral_map hpr.measurable.aemeasurable (meas_kernel μ _ _ _ _ _ _).aestronglyMeasurable]
    _ = _ := kernel_mean μ _ _ _ _ _ _

noncomputable def weight (μ : Measure ℝ) (a b c ax f e : ℝ) : ℝ :=
  4 * ∫ v, (below μ a b (c*|v|)-1/2) * (below μ ax f (e*|v|)-1/2) ∂μ

private theorem fold_abs (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (a b c ax f e : ℝ) :
    4 * (∫ v, (below μ a b (c*v)-1/2) * (below μ ax f (e*v)-1/2) ∂μ) =
      weight μ a b c ax f e := by
  unfold weight
  apply congrArg (_ * ·)
  apply integral_congr_ae
  filter_upwards with u
  rcases le_or_gt 0 u with hu|hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu,mul_neg,mul_neg,CycleWeights.below_odd μ hsym,CycleWeights.below_odd μ hsym,neg_mul_neg]

private theorem coeff_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ) (a b c ax f e : ℝ) :
    weight μ a b c ax f (-e) = -weight μ a b c ax f e := by
  unfold weight
  simp_rw [neg_mul,CycleWeights.below_odd μ hsym,mul_neg,integral_neg,mul_neg]

theorem left_correlation {ι β : Type*} [Fintype ι] [Fintype β] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (x : β) (hp : h.left x ≠ g.predecessor (h.left x))
    (hd : h.left x ≠ h.right x) (hθ : g.field (h.left x) = 0) :
    (∫ y, raw g h {h.left x} {x} y ∂(sharedLaw μ).prod (privateLaw μ)) =
      weight μ (g.a (h.left x)) (g.b (h.left x)) (g.c (h.left x)) (h.a x) (-(h.c x)) (h.b x) := by
  rw [correlation_signed μ g h x (h.left x) (h.right x) (h.b x) (-(h.c x)) hp hd hθ (fun _ => by ring)]
  exact fold_abs μ hsym _ _ _ _ _ _

theorem right_correlation {ι β : Type*} [Fintype ι] [Fintype β] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsym : MeasurePreserving (fun t : ℝ => -t) μ μ)
    (g : CellTests.LinearCycle ι) (h : Bridges ι β) (x : β) (hp : h.right x ≠ g.predecessor (h.right x))
    (hd : h.left x ≠ h.right x) (hθ : g.field (h.right x) = 0) :
    (∫ y, raw g h {h.right x} {x} y ∂(sharedLaw μ).prod (privateLaw μ)) =
      -weight μ (g.a (h.right x)) (g.b (h.right x)) (g.c (h.right x)) (h.a x) (h.b x) (h.c x) := by
  rw [correlation_signed μ g h x (h.right x) (h.left x) (-(h.c x)) (h.b x) hp hd.symm hθ (fun _ => by ring),
    fold_abs μ hsym, coeff_neg μ hsym]

theorem weight_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c ax f e : ℝ)
    {t s l C : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (h1 : ∀ y, 0 ≤ y → l * min (t*y) 1 ≤ below μ a b (c*y)-1/2 ∧
        below μ a b (c*y)-1/2 ≤ C * min (t*y) 1)
    (h2 : ∀ y, 0 ≤ y → l * min (s*y) 1 ≤ below μ ax f (e*y)-1/2 ∧
        below μ ax f (e*y)-1/2 ≤ C * min (s*y) 1) :
    4*l^2*Truncation.joint μ t s ≤ weight μ a b c ax f e ∧
      weight μ a b c ax f e ≤ 4*C^2*Truncation.joint μ t s := by
  let L (x : ℝ) := below μ a b (c*|x|)-1/2
  let R (x : ℝ) := below μ ax f (e*|x|)-1/2
  let u := Truncation.clip t
  let v := Truncation.clip s
  have hL : Measurable L := (((CycleWeights.below_monotone μ a b).measurable).comp (measurable_const.mul (continuous_abs.measurable))).sub measurable_const
  have hR : Measurable R := (((CycleWeights.below_monotone μ ax f).measurable).comp (measurable_const.mul (continuous_abs.measurable))).sub measurable_const
  have hi : Integrable (fun x => L x * R x) μ := by
    apply int_unit _ (hL.mul hR)
    intro x
    change ‖L x * R x‖ ≤ 1
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hL' := CycleWeights.below_center_abs μ a b (c*|x|)
    have hR' := CycleWeights.below_center_abs μ ax f (e*|x|)
    exact (mul_le_of_le_one_right (abs_nonneg _) (by dsimp [R]; linarith)).trans (by dsimp [L]; linarith)
  have hint := Truncation.integrable_clip_mul μ ht hs
  have lower : l^2 * Truncation.joint μ t s ≤ ∫ x, L x * R x ∂μ := by
    unfold Truncation.joint
    rw [← integral_const_mul]
    apply integral_mono (hint.const_mul _) hi
    intro x
    have le₁ := (h1 |x| (abs_nonneg x)).1
    have le₂ := (h2 |x| (abs_nonneg x)).1
    have ht' := Truncation.clip_nonneg ht x
    have hs' := Truncation.clip_nonneg hs x
    calc
      _ = (l * u x) * (l * v x) := by dsimp [u,v]; ring
      _ ≤ _ := mul_le_mul le₁ le₂ (mul_nonneg hl hs') ((mul_nonneg hl ht').trans le₁)
  have upper : (∫ x, L x * R x ∂μ) ≤ C^2 * Truncation.joint μ t s := by
    unfold Truncation.joint
    rw [← integral_const_mul]
    apply integral_mono hi (hint.const_mul _)
    intro x
    have ht' := Truncation.clip_nonneg ht x
    have hs' := Truncation.clip_nonneg hs x
    obtain ⟨_,le₁⟩ := h1 |x| (abs_nonneg x)
    obtain ⟨hle,le₂⟩ := h2 |x| (abs_nonneg x)
    calc
      _ ≤ (C * u x) * (C * v x) := mul_le_mul le₁ le₂ ((mul_nonneg hl hs').trans hle) (mul_nonneg hC ht')
      _ = _ := by dsimp [u,v]; ring
  change 4*l^2*Truncation.joint μ t s ≤ 4*(∫ x, L x*R x ∂μ) ∧
    4*(∫ x, L x*R x ∂μ) ≤ 4*C^2*Truncation.joint μ t s
  constructor <;> linarith only [lower,upper]

theorem joint_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < Truncation.joint μ t s := by
  let k := fun x => Truncation.clip t x * Truncation.clip s x
  have full : Function.support k =ᵐ[μ] Set.univ := by
    filter_upwards [μ.ae_ne (0 : ℝ)] with x hx
    have hp : 0 < k x := mul_pos (lt_min (mul_pos ht (abs_pos.mpr hx)) zero_lt_one)
      (lt_min (mul_pos hs (abs_pos.mpr hx)) zero_lt_one)
    simp [Function.mem_support, hp.ne']
  change 0 < ∫ x, k x ∂μ
  rw [integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (Truncation.clip_nonneg ht.le x) (Truncation.clip_nonneg hs.le x))
    (Truncation.integrable_clip_mul μ ht.le hs.le), measure_congr full]
  simp

theorem weight_bounds_of_windows (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a b c ax f e : ℝ)
    {J r G C₀ t s : ℝ}
    (W : LocalDensityResponse.Window (LocalDensityResponse.residualLaw μ a b) J r G)
    (W' : LocalDensityResponse.Window (LocalDensityResponse.residualLaw μ ax f) J r G)
    (hC : 0 < C₀) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hc : t/C₀ ≤ c) (hc' : c ≤ C₀*t) (he : s/C₀ ≤ e) (he' : e ≤ C₀*s) :
    4*(11*J/12 * min r (1/C₀))^2*Truncation.joint μ t s ≤ weight μ a b c ax f e ∧
    weight μ a b c ax f e ≤ 4*(max 1 (C₀*G))^2*Truncation.joint μ t s := by
  have hJ := W.J_pos
  have hr := W.radius_pos
  exact weight_bounds μ a b c ax f e ht hs (by positivity)
    (zero_le_one.trans (le_max_left ..))
    (fun _ hy => LocalDensityResponse.projected_bounds μ hsym a b W hC ht hy hc hc')
    (fun _ hy => LocalDensityResponse.projected_bounds μ hsym ax f W' hC hs hy he he')

end MostLikelyDelaunay.BridgeWeights
