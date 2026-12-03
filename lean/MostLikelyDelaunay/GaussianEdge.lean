-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianAngle

open MeasureTheory ProbabilityTheory
namespace MostLikelyDelaunay.GaussianEdge

noncomputable section
abbrev normal := gaussianReal 0 1
abbrev coordinates := Complex.measurableEquivRealProd
abbrev pair := normal.prod normal
abbrev normFac := Real.sqrt 2

theorem standardPair : MeasurePreserving coordinates.symm pair PlanarGaussian.law :=
  ⟨coordinates.symm.measurable,rfl⟩

theorem invariant (R : ℂ ≃ₗᵢ[ℝ] ℂ) :
    MeasurePreserving R PlanarGaussian.law PlanarGaussian.law := by
  let g := fun (r : ℝ) => ENNReal.ofReal (NormalCDF.alpha^2 * Real.exp (-(r^2)/2))
  have radial : PlanarGaussian.law = RadialProjection.law g := PlanarGaussian.law_eq_withDensity
  rw [radial]
  exact RadialProjection.preserves g (by dsimp [g]; fun_prop) R

def rotate (u : ℂ) (unit : ‖u‖=1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let h : u ≠ 0 := by intro e; simp [e] at unit
  { DistribMulAction.toLinearEquiv ℝ ℂ (Units.mk0 u h) with
    norm_map' := fun z => show ‖u*z‖=‖z‖ by rw [norm_mul,unit,one_mul] }

def mix (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1+p.2)/normFac,(p.2-p.1)/normFac)

theorem mix_preserves : MeasurePreserving mix pair pair := by
  let u : ℂ := ⟨1/normFac,-(1/normFac)⟩
  have hu : ‖u‖=1 := by
    have sq : ‖u‖^2=1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change (1/normFac)*(1/normFac)+(-(1/normFac))*(-(1/normFac)) = 1
      rw [show (1/normFac)*(1/normFac)+(-(1/normFac))*(-(1/normFac))=2/normFac^2 by ring]
      norm_num [normFac]
    nlinarith [norm_nonneg u]
  have mp := standardPair.symm.comp ((invariant (rotate u hu)).comp standardPair)
  convert mp using 1
  funext p
  apply Prod.ext
  · change (p.1+p.2)/normFac= (1/normFac)*p.1-(-(1/normFac))*p.2
    ring
  · change (p.2-p.1)/normFac= (1/normFac)*p.2+(-(1/normFac))*p.1
    ring

def projected (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (((p.2.1+p.2.2)/normFac-p.1)/normFac,(p.2.2-p.2.1)/normFac)

theorem projected_preserves : MeasurePreserving projected (normal.prod pair) pair := by
  have h1 := (MeasurePreserving.id normal).prod mix_preserves
  have h2 := (measurePreserving_prodAssoc normal normal normal).symm
  have h3 := mix_preserves.prod (MeasurePreserving.id normal)
  have h4 := (measurePreserving_snd (μ := normal) (ν := normal)).prod (MeasurePreserving.id normal)
  exact h4.comp (h3.comp (h2.comp h1))

theorem same_side :
    (normal.prod pair).real {p : ℝ × ℝ × ℝ |
      0 < (p.2.1-p.1/normFac)*(p.2.2-p.1/normFac)} =
      1/2+Real.arcsin (1/3)/Real.pi := by
  let W := {z : ℂ | |z.im| < normFac * |z.re|}
  have mw : MeasurableSet W := by apply measurableSet_lt <;> fun_prop
  have mp := standardPair.comp projected_preserves
  have ev : (fun p => coordinates.symm (projected p)) ⁻¹' W =
      {p : ℝ × ℝ × ℝ | 0 < (p.2.1-p.1/normFac)*(p.2.2-p.1/normFac)} := by
    ext p
    rcases p with ⟨u,c,d⟩
    change |(d-c)/normFac| < normFac*|((c+d)/normFac-u)/normFac| ↔ _
    have pos : 0 < normFac := by positivity
    have sq : normFac^2=2 := Real.sq_sqrt (by norm_num)
    rw [abs_div,abs_div,abs_of_pos pos,mul_div_cancel₀ _ pos.ne']
    rw [show (c+d)/normFac-u=(c+d-u*normFac)/normFac by field_simp, abs_div,
      abs_of_pos pos,div_lt_div_iff_of_pos_right pos]
    change _ ↔ 0 < (c-u/normFac)*(d-u/normFac)
    have half : u/normFac=u*normFac/2 := by
      field_simp [pos.ne']
      nlinarith only [congrArg (fun x : ℝ => u*x) sq]
    rw [half,←sq_lt_sq]
    constructor <;> intro h <;> nlinarith only [h]
  rw [←ev]
  exact (congrArg ENNReal.toReal (mp.measure_preimage (s := W) mw.nullMeasurableSet)).trans
    GaussianAngle.edge_angle

end
end MostLikelyDelaunay.GaussianEdge
