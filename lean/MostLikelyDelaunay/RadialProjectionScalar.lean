-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RadialProjectionTheorem
import MostLikelyDelaunay.Parity

open MeasureTheory Complex Set
open scoped ENNReal InnerProductSpace

namespace MostLikelyDelaunay.RadialProjection

theorem scalar_density {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ r,0≤φ r)
    {M : ℝ} (hb : ∀ r,φ r≤M) [IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r)))] :
    let ν := law (fun r => ENNReal.ofReal (φ r))
    ∃ (g : ℝ → ℝ) (G : ℝ), Measurable g ∧ (∀ x, 0≤g x ∧ g x≤G) ∧
      (∀ x, g (-x)=g x) ∧ Integrable g ∧ (∫ x, g x)=1 ∧
      ∀ u : ℂ, ‖u‖=1 → ν.map (fun z => inner ℝ u z) = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let ρ := fun r => ENNReal.ofReal (φ r)
  have mr : Measurable ρ := hm.ennreal_ofReal
  let C := 2*ENNReal.ofReal M+2*weighted ρ
  have finite : C≠∞ := by
    have ht : weighted ρ≠∞ := (weighted_finite hm hp).ne
    dsimp [C]; finiteness
  have bd (x : ℝ) : density ρ x≤C := slice_bound ρ mr (fun r => ENNReal.ofReal_le_ofReal (hb r)) x
  have fin (x : ℝ) : density ρ x≠∞ := ne_top_of_le_ne_top finite (bd x)
  let g := fun x => (density ρ x).toReal
  have gm : Measurable g := (density_measurable mr).ennreal_toReal
  have geq : (fun x => ENNReal.ofReal (g x)) = density ρ := funext fun x => ENNReal.ofReal_toReal (fin x)
  have mass : (∫⁻ x, ENNReal.ofReal (g x))=1 := by
    rw [geq]
    have prob := measure_univ (μ:=(law ρ).map Complex.re)
    rwa [real_part_law mr,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at prob
  have gn (x : ℝ) : 0≤g x := ENNReal.toReal_nonneg
  refine ⟨g,C.toReal,gm,fun x => ⟨gn x,ENNReal.toReal_mono finite (bd x)⟩,?_,?_,?_,?_⟩
  · intro x; simp [g,density,radius]
  · refine ⟨gm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ gn)).2 ?_⟩
    rw [mass]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ gn) gm.aestronglyMeasurable,mass,ENNReal.toReal_one]
  · intro u hu
    obtain ⟨_,_,_,_,all⟩ := unit_projections hm hp hb
    exact ((all u hu).map_eq.trans (real_part_law mr)).trans (by rw [geq])

theorem cdf_regular {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ r,0≤φ r)
    {M : ℝ} (hb : ∀ r,φ r≤M) [IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r)))] :
    let μ := (law (fun r => ENNReal.ofReal (φ r))).map Complex.re
    ∃ G : ℝ, 0≤G ∧ (∀ x y, |LocalMeans.cdf μ x - LocalMeans.cdf μ y|≤G*|x-y|) ∧
      ∀ x, LocalMeans.cdf μ (-x)=1-LocalMeans.cdf μ x := by
  let ρ := fun r => ENNReal.ofReal (φ r)
  let μ := (law ρ).map Complex.re
  have isprob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff Complex.continuous_re.measurable.aemeasurable).2 inferInstance
  have atomless : NullSingletonClass μ := by
    change NullSingletonClass ((law ρ).map Complex.re)
    rw [real_part_law hm.ennreal_ofReal]; infer_instance
  obtain ⟨G,hG,dom,sym,_⟩ := unit_projections hm hp hb
  exact ⟨G,hG,Truncation.cdf_lipschitz_of_domination μ hG dom,Parity.cdf_neg μ sym⟩

end MostLikelyDelaunay.RadialProjection
