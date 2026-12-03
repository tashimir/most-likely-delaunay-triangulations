-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RadialProjectionDensity

open MeasureTheory Set Complex
open scoped ENNReal InnerProductSpace

namespace MostLikelyDelaunay.RadialProjection

theorem unit_projections {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ r,0≤φ r)
    {M : ℝ} (hb : ∀ r,φ r≤M)
    [IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r)))] :
    let ρ := fun r => ENNReal.ofReal (φ r)
    let μ := (law ρ).map Complex.re
    ∃ G : ℝ, 0≤G ∧ μ≤ENNReal.ofReal G • volume ∧
      MeasurePreserving (fun x : ℝ => -x) μ μ ∧
      ∀ u : ℂ, ‖u‖=1 → MeasurePreserving (fun z => inner ℝ u z) (law ρ) μ := by
  let ρ := fun r => ENNReal.ofReal (φ r)
  have mr : Measurable ρ := hm.ennreal_ofReal
  let C := 2*ENNReal.ofReal M+2*weighted ρ
  have finite : C≠∞ := by
    have ht : weighted ρ≠∞ := (weighted_finite hm hp).ne
    dsimp [C]; finiteness
  have one : (fun z : ℂ => inner ℝ (1:ℂ) z)=Complex.re := by
    funext z; change (z * star (1:ℂ)).re=z.re; simp
  change ∃ G : ℝ, 0≤G ∧ _ ∧ _ ∧ _
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_,?_,?_⟩
  · rw [ENNReal.ofReal_toReal finite,real_part_law mr,← withDensity_const]
    apply withDensity_mono
    exact ae_of_all _ fun x => slice_bound ρ mr (fun r => ENNReal.ofReal_le_ofReal (hb r)) x
  · have h := symmetric ρ mr (1:ℂ)
    change MeasurePreserving _ ((law ρ).map (fun z => inner ℝ (1:ℂ) z)) _ at h
    rw [one] at h
    exact h
  · intro u hu
    refine ⟨(continuous_const.inner continuous_id).measurable,?_⟩
    have h := common ρ mr (u:=(1:ℂ)) (v:=u) (by simp [hu])
    rw [one] at h; exact h

theorem of_planar_density {d : ℂ → ℝ} (hm : Measurable d) (hp : ∀ z,0≤d z)
    {M : ℝ} (hb : ∀ z,d z≤M) (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → d z=d w)
    (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (density_eq : ν=volume.withDensity (fun z => ENNReal.ofReal (d z))) :
    let μ := ν.map Complex.re
    ∃ G : ℝ, 0≤G ∧ μ≤ENNReal.ofReal G • volume ∧
      MeasurePreserving (fun x : ℝ => -x) μ μ ∧
      ∀ u : ℂ, ‖u‖=1 → MeasurePreserving (fun z => inner ℝ u z) ν μ := by
  let φ := fun r : ℝ => d (r:ℂ)
  have rad : ν=law (fun r => ENNReal.ofReal (φ r)) := by
    rw [density_eq,law]; congr 1; funext z
    rw [show d z=φ ‖z‖ from radial z _ (by simp)]
  have : IsProbabilityMeasure (law (fun r => ENNReal.ofReal (φ r))) := rad ▸ inferInstance
  rw [rad]
  exact unit_projections (hm.comp Complex.continuous_ofReal.measurable) (fun r => hp r) (fun r => hb r)

end MostLikelyDelaunay.RadialProjection
