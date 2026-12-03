-- Supports "Uniform convergence of test densities" in the paper.
import MostLikelyDelaunay.DensityStability
import MostLikelyDelaunay.DensityNormalization
import MostLikelyDelaunay.WeightInstances
import MostLikelyDelaunay.MixtureDensity
import Mathlib.Topology.UniformSpace.HeineCantor

open MeasureTheory Filter
open scoped Topology

namespace MostLikelyDelaunay.DensityUniformLimit

open DensityStability

private theorem integrable_eval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {K : ℝ} (hf : Measurable f) (hfK : ∀ x, |f x| ≤ K) (p : Params) :
    Integrable (fun z => f (point p z)) (law μ) := by
  have hm : Measurable (point p) := by unfold point; fun_prop
  unfold law
  exact (integrable_const K).mono' (hf.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun _ => hfK _)

theorem uniform_mixture (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : UniformContinuous f) {K : ℝ} (hfK : ∀ x, |f x| ≤ K) :
    UniformContinuous (mixture μ f) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  obtain ⟨τ,ht,hfτ⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (by positivity : 0 < ε/2)
  let h (x : ℝ) := min |x| τ
  have hm : Continuous h := by unfold h; fun_prop
  have hn (x : ℝ) : 0 ≤ h x := le_min (abs_nonneg _) ht.le
  have hb (x : ℝ) : |h x| ≤ τ := by rw [abs_of_nonneg (hn x)]; exact min_le_right _ _
  let M := 2*(K+1)/τ
  have hK := (abs_nonneg (f 0)).trans (hfK 0)
  have hM : 0 < M := by dsimp [M]; positivity
  have point_bound (x y : ℝ) : |f x-f y| ≤ ε/2 + M*h (x-y) := by
    by_cases hd : |x-y| < τ
    · exact (le_of_lt (hfτ (a := x) (b := y) hd)).trans
        (le_add_of_nonneg_right (mul_nonneg hM.le (hn _)))
    · have hh : h (x-y) = τ := min_eq_right (le_of_not_gt hd)
      rw [hh,show M*τ = 2*(K+1) from div_mul_cancel₀ _ ht.ne']
      have hab := abs_sub (f x) (f y)
      linarith [hfK x, hfK y]
  have hE := continuous_mixture μ hm hb
  have hzero : mixture μ h 0 = 0 := by simp [mixture,point,h,ht.le]
  obtain ⟨r,hr,hrE⟩ := Metric.continuousAt_iff.mp (hE.continuousAt (x := 0))
    (ε/(2*M)) (by positivity)
  refine ⟨r,hr,?_⟩
  intro p q hpq
  have hd : dist (p-q) 0 < r := by rwa [dist_zero_right, ← dist_eq_norm]
  have hap := hrE hd
  rw [hzero,Real.dist_eq, sub_zero] at hap
  have small := (lt_div_iff₀ (by positivity : 0 < 2*M)).mp ((le_abs_self _).trans_lt hap)
  let k (z : Shifts) := h (point (p-q) z)
  have hk := integrable_eval μ hm.measurable hb (p-q)
  have hp := integrable_eval μ hf.continuous.measurable hfK p
  have hq := integrable_eval μ hf.continuous.measurable hfK q
  have inst : IsProbabilityMeasure (law μ) := by unfold law; infer_instance
  calc
    dist (mixture μ f p) (mixture μ f q)
        = |∫ z, f (point p z)-f (point q z) ∂law μ| := by
            rw [Real.dist_eq,integral_sub hp hq]; rfl
    _ ≤ ∫ z, |f (point p z)-f (point q z)| ∂law μ :=
      norm_integral_le_integral_norm (μ := law μ) (fun z => f (point p z)-f (point q z))
    _ ≤ ∫ z, ε/2+M*k z ∂law μ := by
      apply integral_mono (hp.sub hq).abs ((integrable_const _).add (hk.const_mul _))
      intro z
      have hx : point (p-q) z = point p z-point q z := by
        dsimp [point]; ring
      change |f (point p z)-f (point q z)| ≤ ε/2+M*h (point (p-q) z)
      rw [hx]
      exact point_bound _ _
    _ = ε/2 + M*mixture μ h (p-q) := by
      change (∫ z, ε/2+M*k z ∂law μ) = ε/2 + M*∫ z, k z ∂law μ
      rw [integral_add (integrable_const _) (hk.const_mul _),integral_const_mul]
      simp [k]
    _ < ε := by linarith

theorem uniform_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    UniformContinuousOn (mixture μ g) {p : Params | 1/2 ≤ p.1.2} := by
  have hG := (h0 0).trans (hg 0)
  have gb (x : ℝ) : |g x| ≤ G := by simpa [abs_of_nonneg (h0 x)] using hg x
  have gi := integrable_of_integral_eq_one (DensityNormalization.integral_density μ g gm h0 hlaw)
  have hdom := DensityNormalization.domination μ g hlaw hg
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  let δ := ε/(8*(G+1))
  have den : 0 < 8*(G+1) := by positivity
  have hδ : 0 < δ := div_pos he den
  obtain ⟨f, hcomp, herr, hc, hi⟩ := gi.exists_hasCompactSupport_integral_sub_le hδ
  obtain ⟨K,hK⟩ := hcomp.exists_bound_of_continuous hc
  have hfu := uniform_mixture μ (hcomp.uniformContinuous_of_continuous hc) hK
  obtain ⟨r,hr,hfε⟩ := Metric.uniformContinuous_iff.mp hfu (ε/2) (by positivity : 0 < ε/2)
  have small : 2*G*δ ≤ ε/4 := by
    have e : δ*(8*(G+1)) = ε := div_mul_cancel₀ _ den.ne'
    nlinarith only [e,hδ.le]
  have approx (p : Params) (ha : 1/2 ≤ p.1.2) :
      dist (mixture μ g p) (mixture μ f p) ≤ ε/4 := by
    rw [Real.dist_eq]
    apply le_trans (affine_approx μ gm hc.measurable gb hK p (D := 2*G*δ) ?_) small
    intro b
    have h := AffineDomination.integral_le μ G hG hdom p.1.2 ha b (fun x => |g x-f x|)
      (fun _ => abs_nonneg _) (gi.sub hi).abs
    exact h.trans (mul_le_mul_of_nonneg_left herr (by positivity))
  refine ⟨r,hr,?_⟩
  intro p hp q hq hd
  calc
    _ ≤ dist (mixture μ g p) (mixture μ f p) + dist (mixture μ f p) (mixture μ f q) +
        dist (mixture μ f q) (mixture μ g q) := dist_triangle4 _ _ _ _
    _ < ε := by
      have h₁ := approx p hp
      have h₂ := approx q hq
      rw [dist_comm (mixture μ g q)] at h₂
      linarith [hfε hd]

theorem uniform_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∀ ε>0, ∃ r>0, ∀ a b c : ℝ, |a-1| < r → |b| < r → |c| < r → ∀ y : ℝ,
      |mixture μ g ((y,a),(b,c)) - mixture μ g ((y,1),(0,0))| < ε := by
  intro ε he
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp (uniform_density μ gm h0 hg hlaw) ε he
  refine ⟨min δ (1/2), lt_min hδ (by norm_num),?_⟩
  intro a b c ha hb hc y
  have hab := abs_lt.mp (ha.trans_le (min_le_right _ _))
  apply H ((y,a),(b,c)) (by change 1/2 ≤ a; linarith [hab.1])
    ((y,1),(0,0)) (by change (1/2:ℝ) ≤ 1; norm_num)
  simpa only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_lt_iff] using
    And.intro (And.intro hδ (ha.trans_le (min_le_left _ _)))
      (And.intro (hb.trans_le (min_le_left _ _)) (hc.trans_le (min_le_left _ _)))

theorem spatial_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (a b c : ℝ) (ha : 1/2 ≤ a) :
    UniformContinuous (fun y : ℝ => mixture μ g ((y,a),(b,c))) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp (uniform_density μ gm h0 hg hlaw) ε he
  refine ⟨δ,hδ,?_⟩
  intro y y' hy
  exact H _ ha _ ha (by simpa [Prod.dist_eq] using hy)

theorem affineLaw_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) (a b c : ℝ) :
    WeightInstances.affineLaw μ a b c =
      volume.withDensity (fun y => ENNReal.ofReal (mixture μ g ((y,a),(b,c)))) := by
  let shift (z : Shifts) := a*z.1+b*z.2.1+c*z.2.2
  have hm : Measurable shift := by unfold shift; fun_prop
  have h := MixtureDensity.residual_density (μ.prod (μ.prod μ)) μ g gm h0 hg hlaw shift hm
  refine h.trans ?_
  apply withDensity_congr_ae
  apply Eventually.of_forall
  intro y
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  apply congrArg g
  dsimp [point,shift]
  ring

theorem affineLaw_symmetric (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a b c : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (WeightInstances.affineLaw μ a b c)
      (WeightInstances.affineLaw μ a b c) := by
  let v := fun x : (ℝ × (ℝ × ℝ)) × ℝ => x.2 - (a*x.1.1 + b*x.1.2.1 + c*x.1.2.2)
  let flip := Prod.map (Prod.map (fun x : ℝ => -x) (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)))
    (fun x : ℝ => -x)
  have hv : Measurable v := by dsimp [v]; fun_prop
  have hf : MeasurePreserving flip ((μ.prod (μ.prod μ)).prod μ) ((μ.prod (μ.prod μ)).prod μ) :=
    (hsym.prod (hsym.prod hsym)).prod hsym
  refine ⟨measurable_neg, ?_⟩
  change (((μ.prod (μ.prod μ)).prod μ).map v).map (fun x : ℝ => -x) =
    ((μ.prod (μ.prod μ)).prod μ).map v
  rw [Measure.map_map measurable_neg hv]
  have he : (fun x : ℝ => -x) ∘ v = v ∘ flip := by
    funext x
    change -(x.2 - (a*x.1.1 + b*x.1.2.1 + c*x.1.2.2)) =
      -x.2 - (a*(-x.1.1) + b*(-x.1.2.1) + c*(-x.1.2.2))
    ring
  rw [he, ← Measure.map_map hv hf.measurable, hf.map_eq]

theorem symmetric_continuous_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a b c : ℝ) (ha : 1/2 ≤ a) :
    MeasurePreserving (fun x : ℝ => -x) (WeightInstances.affineLaw μ a b c)
      (WeightInstances.affineLaw μ a b c) ∧
    WeightInstances.affineLaw μ a b c =
      volume.withDensity (fun y => ENNReal.ofReal (mixture μ g ((y,a),(b,c)))) ∧
    Continuous (fun y : ℝ => mixture μ g ((y,a),(b,c))) ∧
    ∀ y : ℝ, 0 ≤ mixture μ g ((y,a),(b,c)) ∧ mixture μ g ((y,a),(b,c)) ≤ G := by
  refine ⟨affineLaw_symmetric μ hsym a b c, affineLaw_density μ gm h0 hg hlaw a b c,
    (spatial_uniform μ gm h0 hg hlaw a b c ha).continuous, fun y => ⟨?_, ?_⟩⟩
  · unfold mixture
    exact integral_nonneg fun z => h0 _
  · unfold mixture law
    calc ∫ z, g (point ((y,a),(b,c)) z) ∂(μ.prod (μ.prod μ)) ≤ ∫ _z, G ∂(μ.prod (μ.prod μ)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => h0 _) (integrable_const G)
            (Eventually.of_forall fun z => hg _)
      _ = G := by simp

end MostLikelyDelaunay.DensityUniformLimit
