-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.Moment
import MostLikelyDelaunay.UniformDensity

namespace MostLikelyDelaunay.MomentResponse
open MeasureTheory Filter DensityStability WeightInstances
open scoped Topology ENNReal

theorem uniform_slope (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x))) {ε : ℝ} (he : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∀ y a b c : ℝ, 0<y → y≤r → |a-1|≤r → |b|≤r → |c|≤r →
      |(affineLaw μ a b c).real (Set.Ioc 0 y)/y - ∫ u, g u ∂μ| ≤ ε := by
  let : IsProbabilityMeasure (law μ) := by unfold law; infer_instance
  let J := ∫ u, g u ∂μ
  have gb (x : ℝ) : |g x|≤G := by rw [abs_of_nonneg (h0 x)]; exact cap x
  have cont := continuousAt_density μ gm
    (integrable_of_integral_eq_one (DensityNormalization.integral_density μ g gm h0 hlaw))
    ((h0 0).trans (cap 0)) gb (DensityNormalization.domination μ g hlaw cap)
  obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp cont ε he
  refine ⟨δ/2,by positivity,?_⟩
  intro y a b c hy hyr ha hb hc
  let shift (z : Shifts) := a*z.1+b*z.2.1+c*z.2.2
  let d (v : ℝ) := ∫ z, g (v+shift z) ∂law μ
  have hs : Measurable shift := by unfold shift; fun_prop
  have hd : Measurable d := ((gm.comp (measurable_fst.add (hs.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν:=law μ)).measurable
  have dp (v : ℝ) : 0≤d v := integral_nonneg (fun _ => h0 _)
  have bound (v : ℝ) : d v≤G := by
    have i : Integrable (fun z => g (v+shift z)) (law μ) :=
      (integrable_const G).mono' (gm.comp (measurable_const.add hs)).aestronglyMeasurable (Eventually.of_forall (fun z => gb _))
    exact (integral_mono i (integrable_const G) (fun _ => cap _)).trans (by simp [law])
  have dens : affineLaw μ a b c = volume.withDensity (fun v => ENNReal.ofReal (d v)) :=
    MixtureDensity.residual_density (law μ) μ g gm h0 cap hlaw shift hs
  have localBd (v : ℝ) (hv : v ∈ Set.Ioc 0 y) : J-ε≤d v ∧ d v≤J+ε := by
    have dis : dist ((v,a),(b,c)) origin < δ := by
      simp only [origin,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_of_pos hv.1]
      exact ⟨⟨by linarith [hv.2],by linarith⟩,by linarith,by linarith⟩
    have hv' := close dis
    rw [Real.dist_eq,mixture_origin] at hv'
    have iden : d v=mixture μ g ((v,a),(b,c)) := by
      apply integral_congr_ae
      filter_upwards with z
      change g (v+(a*z.1+b*z.2.1+c*z.2.2))=g (v+a*z.1+b*z.2.1+c*z.2.2)
      congr 1
      ring
    rw [←iden] at hv'
    change |d v-J|<ε at hv'
    obtain ⟨l,u⟩ := abs_lt.mp hv'
    constructor <;> linarith
  let S := Set.Ioc (0:ℝ) y
  let V := (volume : Measure ℝ).restrict S
  let : IsFiniteMeasure V := by dsimp [V,S]; infer_instance
  have id : Integrable d V := (integrable_const G).mono' hd.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (dp z)]; exact bound z)
  have p : (affineLaw μ a b c).real S=∫ x, d x ∂V := by
    rw [dens,measureReal_def,withDensity_apply _ measurableSet_Ioc,
      ←ofReal_integral_eq_lintegral_ofReal id (Eventually.of_forall dp)]
    exact ENNReal.toReal_ofReal (integral_nonneg dp)
  have lo : (∫ _ : ℝ, J-ε ∂V) ≤ ∫ x, d x ∂V :=
    integral_mono_ae (integrable_const _) id ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => (localBd x hx).1)
  have hi : (∫ x, d x ∂V) ≤ ∫ _ : ℝ, J+ε ∂V :=
    integral_mono_ae id (integrable_const _) ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => (localBd x hx).2)
  have vol : V.real Set.univ=y := by simp [V,S,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal hy.le]
  rw [integral_const,vol,smul_eq_mul] at lo hi
  rw [show Set.Ioc 0 y=S from rfl,p]
  apply abs_le.mpr
  constructor
  · have l : J-ε≤(∫ x,d x ∂V)/y := (le_div_iff₀ hy).2 (by linarith)
    linarith [l]
  · have u : (∫ x,d x ∂V)/y≤J+ε := (div_le_iff₀ hy).2 (by linarith)
    linarith [u]

theorem slope_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (a b c y : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) (pos : ∀ n, 0<y n) :
    Tendsto (fun n => (affineLaw μ (a n) (b n) (c n)).real (Set.Ioc 0 (y n))/y n)
      atTop (𝓝 (∫ u,g u ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr,H⟩ := uniform_slope μ gm h0 cap hlaw (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp ha r hr,Metric.tendsto_nhds.mp hb r hr,
    Metric.tendsto_nhds.mp hc r hr,Metric.tendsto_nhds.mp hy r hr] with n A B C Y
  simp only [Real.dist_eq,sub_zero,abs_of_pos (pos n)] at A B C Y
  exact (H _ _ _ _ (pos n) Y.le A.le B.le C.le).trans_lt (half_lt_self he)

theorem affine_domination (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x))) (a b c : ℝ) :
    affineLaw μ a b c ≤ ENNReal.ofReal G • volume := by
  let : IsProbabilityMeasure (law μ) := by unfold law; infer_instance
  let shift (z : Shifts) := a*z.1+b*z.2.1+c*z.2.2
  let d (v : ℝ) := ∫ z, g (v+shift z) ∂law μ
  have hs : Measurable shift := by unfold shift; fun_prop
  have dens : affineLaw μ a b c=volume.withDensity (fun v => ENNReal.ofReal (d v)) :=
    MixtureDensity.residual_density (law μ) μ g gm h0 cap hlaw shift hs
  apply DensityNormalization.domination _ _ dens
  intro v
  have i : Integrable (fun z => g (v+shift z)) (law μ) :=
    (integrable_const G).mono' (gm.comp (measurable_const.add hs)).aestronglyMeasurable
      (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 _)]; exact cap _))
  exact (integral_mono i (integrable_const G) (fun _ => cap _)).trans (by simp)

theorem centered (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ) (a b : ℝ) {G : ℝ}
    (dom : affineLaw μ a b 0 ≤ ENNReal.ofReal G • volume) {y : ℝ} (hy : 0≤y) :
    CycleCoefficient.below μ a b y - 1/2 = (affineLaw μ a b 0).real (Set.Ioc 0 y) := by
  let ρ := LocalDensityResponse.residualLaw μ a b
  have eqn : ρ=affineLaw μ a b 0 := residualLaw_eq_affine μ a b
  have bd : ρ ≤ ENNReal.ofReal G • volume := eqn ▸ dom
  let : NullSingletonClass ρ := ⟨fun x => le_antisymm ((bd _).trans (by simp)) (bot_le)⟩
  have sym := LocalDensityResponse.residual_symmetric μ symm a b
  have median := Parity.cdf_neg ρ sym 0
  rw [neg_zero] at median
  have half : LocalMeans.cdf ρ 0=1/2 := by linarith
  have ev : CycleCoefficient.below μ a b y=ρ.real (Set.Iio y) := by
    unfold ρ LocalDensityResponse.residualLaw
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iio]
    rfl
  rw [ev,measureReal_congr (μ:=ρ) Iio_ae_eq_Iic,←half,←eqn]
  have sets : Set.Iic y \ Set.Iic 0=Set.Ioc 0 y := by ext w; simp [and_comm]
  change ρ.real (Set.Iic y) - ρ.real (Set.Iic 0) = _
  rw [←sets,measureReal_sdiff (Set.Iic_subset_Iic.mpr hy) measurableSet_Iic]

end MostLikelyDelaunay.MomentResponse
