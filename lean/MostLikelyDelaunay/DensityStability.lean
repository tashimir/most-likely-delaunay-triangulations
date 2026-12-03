-- Supports "Uniform convergence of test densities" in the paper.
import MostLikelyDelaunay.CycleWeights
import MostLikelyDelaunay.AffineDomination
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory Filter
open scoped Topology

namespace MostLikelyDelaunay.DensityStability

abbrev Params := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Shifts := ℝ × (ℝ × ℝ)

def origin : Params := ((0,1),(0,0))

def point (p : Params) (z : Shifts) : ℝ := p.1.1+p.1.2*z.1+p.2.1*z.2.1+p.2.2*z.2.2

noncomputable def law (μ : Measure ℝ) : Measure Shifts := μ.prod (μ.prod μ)

noncomputable def mixture (μ : Measure ℝ) (g : ℝ → ℝ) (p : Params) : ℝ :=
  ∫ z, g (point p z) ∂law μ

theorem mixture_origin (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) :
    mixture μ g origin = ∫ u, g u ∂μ := by
  simp [mixture,origin,point,law,integral_fun_fst]

theorem continuous_mixture (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) : Continuous (mixture μ f) := by
  unfold mixture law
  apply continuous_of_dominated (bound := fun _ => K)
  · intro p
    have hm : Measurable (point p) := by unfold point; fun_prop
    exact (hf.measurable.comp hm).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall (fun _ => hK _)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro z; exact hf.comp (by unfold point; fun_prop)

theorem affine_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] {g f : ℝ → ℝ}
    (gm : Measurable g) (fm : Measurable f) {G K : ℝ} (gb : ∀ x, |g x| ≤ G)
    (fb : ∀ x, |f x| ≤ K) (p : Params) {D : ℝ}
    (cmp : ∀ b, (∫ u, |g (p.1.2*u + b) - f (p.1.2*u + b)| ∂μ) ≤ D) :
    |mixture μ g p - mixture μ f p| ≤ D := by
  let v (s : ℝ → ℝ) (z : Shifts) := s (point p z)
  have hi (s : ℝ → ℝ) (sm : Measurable s) (C : ℝ) (sb : ∀ x, |s x| ≤ C) :
      Integrable (v s) (μ.prod (μ.prod μ)) := by
    have hm : Measurable (point p) := by unfold point; fun_prop
    apply (integrable_const C).mono' (sm.comp hm).aestronglyMeasurable
    exact Eventually.of_forall fun _ => sb _
  have ig := hi g gm G gb
  have if' := hi f fm K fb
  unfold mixture law
  change |(∫ z, v g z ∂_) - ∫ z, v f z ∂_| ≤ _
  rw [← integral_sub ig if']
  let e (z : Shifts) := |v g z-v f z|
  calc
    _ ≤ ∫ z, e z ∂μ.prod (μ.prod μ) := norm_integral_le_integral_norm (μ := μ.prod (μ.prod μ)) (fun z => v g z-v f z)
    _ = ∫ w, ∫ u, e (u,w) ∂μ ∂μ.prod μ := integral_prod_symm e (ig.sub if').abs
    _ ≤ ∫ _ : ℝ × ℝ, D ∂μ.prod μ := by
      apply integral_mono ((ig.sub if').abs.swap.integral_prod_left) (integrable_const _)
      intro w
      have hx (u : ℝ) : point p (u,w) = p.1.2*u + (p.1.1+p.2.1*w.1+p.2.2*w.2) := by unfold point; ring
      change (∫ u, |g (point p (u,w)) - f (point p (u,w))| ∂μ) ≤ D
      simpa only [hx] using cmp (p.1.1+p.2.1*w.1+p.2.2*w.2)
    _ = D := by simp

theorem continuousAt_of_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (hG : 0 ≤ G) (gb : ∀ x, |g x| ≤ G)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ f : ℝ → ℝ, Continuous f ∧ (∃ K, ∀ x, |f x| ≤ K) ∧
      ∀ a b : ℝ, 1/2 ≤ a → (∫ u, |g (a*u+b)-f (a*u+b)| ∂μ) ≤ 2*G*δ) :
    ContinuousAt (mixture μ g) origin := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(8*(G+1))
  have den : 0 < 8*(G+1) := by positivity
  have hδ : 0 < δ := div_pos hε den
  obtain ⟨f,hf,⟨K,hK⟩,hb⟩ := approx δ hδ
  have small : 2*G*δ ≤ ε/4 := by
    have e : δ*(8*(G+1)) = ε := div_mul_cancel₀ _ den.ne'
    nlinarith only [e,hδ.le]
  have bd (p : Params) (ha : 1/2 ≤ p.1.2) : dist (mixture μ g p) (mixture μ f p) ≤ ε/4 := by
    rw [Real.dist_eq]
    exact (affine_approx μ gm hf.measurable gb hK p (fun b => hb _ b ha)).trans small
  have ha : ∀ᶠ p : Params in 𝓝 origin, 1/2 ≤ p.1.2 := by
    have h : ContinuousAt (fun p : Params => p.1.2) origin := by fun_prop
    apply (h.eventually (lt_mem_nhds (a := (1/2:ℝ)) (by norm_num [origin]))).mono
    intro p hp; exact le_of_lt hp
  have hfc : ContinuousAt (mixture μ f) origin := (continuous_mixture μ hf hK).continuousAt
  have hfε := Metric.tendsto_nhds.mp hfc (ε/2) (by positivity : 0 < ε/2)
  filter_upwards [ha,hfε] with p hp hv
  calc
    _ ≤ dist (mixture μ g p) (mixture μ f p) + dist (mixture μ f p) (mixture μ f origin) +
          dist (mixture μ f origin) (mixture μ g origin) := dist_triangle4 _ _ _ _
    _ < ε := by
      have h₁ := bd p hp
      have h₂ := bd origin (by norm_num [origin])
      rw [dist_comm (mixture μ g origin)] at h₂
      linarith

theorem continuousAt_density (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) (gi : Integrable g volume) {G : ℝ} (hG : 0 ≤ G)
    (gb : ∀ x, |g x| ≤ G) (hdom : μ ≤ ENNReal.ofReal G • volume) :
    ContinuousAt (mixture μ g) origin := by
  apply continuousAt_of_approx μ gm hG gb
  intro δ hδ
  obtain ⟨f, hcompact, herr, hf, hfi⟩ := gi.exists_hasCompactSupport_integral_sub_le hδ
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuous hf
  refine ⟨f, hf, ⟨K, hK⟩, ?_⟩
  intro a b ha
  have h := AffineDomination.integral_le μ G hG hdom a ha b (fun y => |g y - f y|)
    (fun y => abs_nonneg _) (gi.sub hfi).abs
  exact h.trans (mul_le_mul_of_nonneg_left herr (by positivity))

theorem window_of_continuous (μ : Measure ℝ) (g : ℝ → ℝ)
    (hc : ContinuousAt (mixture μ g) origin) (hJ : 0 < mixture μ g origin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ y a b c : ℝ, |y| ≤ r → |a-1| ≤ r → |b| ≤ r → |c| ≤ r →
      11/12*mixture μ g origin ≤ mixture μ g ((y,a),(b,c)) ∧
        mixture μ g ((y,a),(b,c)) ≤ 13/12*mixture μ g origin := by
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hc (mixture μ g origin/12) (by positivity)
  refine ⟨min (δ/2) (1/2), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro y a b c hy ha hb hcc
  have hr : min (δ/2) (1/2) < δ := (min_le_left _ _).trans_lt (by linarith)
  have hdist : dist ((y,a),(b,c)) origin < δ := by
    simp only [origin,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨⟨hy.trans_lt hr, ha.trans_lt hr⟩, hb.trans_lt hr, hcc.trans_lt hr⟩
  have h := abs_lt.mp (hball hdist)
  constructor <;> linarith [h.1,h.2]

end MostLikelyDelaunay.DensityStability
