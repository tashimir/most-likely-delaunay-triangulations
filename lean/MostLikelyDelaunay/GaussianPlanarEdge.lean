-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianEdge
import MostLikelyDelaunay.GaussianFourEvent

open MeasureTheory ProbabilityTheory
namespace MostLikelyDelaunay.GaussianPlanarEdge
open GaussianEdge IncirclePolynomial

noncomputable section
abbrev triples := pair.prod (pair.prod pair)
abbrev four := (pair.prod pair).prod (pair.prod pair)

private def regroup (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))
private theorem regroup_preserves : MeasurePreserving regroup (pair.prod pair) (pair.prod pair) := by
  let i := MeasurePreserving.id normal
  let a := measurePreserving_prodAssoc normal normal normal
  let b := measurePreserving_prodAssoc normal normal pair
  have swap : MeasurePreserving Prod.swap pair pair := Measure.measurePreserving_swap
  exact b.symm.comp ((i.prod a).comp ((i.prod (swap.prod i)).comp ((i.prod a.symm).comp b)))

def midpointDifference (p : Point × Point) :=
  ((mix (regroup p).1,mix (regroup p).2))
def frame (p : Point × Point) := (regroup (midpointDifference p)).swap

theorem frame_preserves : MeasurePreserving frame (pair.prod pair) (pair.prod pair) :=
  (Measure.measurePreserving_swap (μ := pair) (ν := pair)).comp
    (regroup_preserves.comp ((mix_preserves.prod mix_preserves).comp regroup_preserves))

def cross (v p : Point) : ℝ := v.1*p.2-v.2*p.1
def projection (v p : Point) : ℝ := cross v p/‖coordinates.symm v‖

theorem projection_preserves {v : Point} (hv : v ≠ 0) :
    MeasurePreserving (projection v) pair normal := by
  let r := ‖coordinates.symm v‖
  have rp : 0 < r := by
    apply norm_pos_iff.mpr
    intro eqn
    apply hv
    exact (coordinates.symm.injective (eqn : coordinates.symm v = coordinates.symm 0))
  have rsq : r^2 = v.1*v.1+v.2*v.2 := Complex.sq_norm _
  let u : ℂ := ⟨v.1/r,-(v.2/r)⟩
  have hu : ‖u‖=1 := by
    have sq : ‖u‖^2=1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change (v.1/r)*(v.1/r)+(-(v.2/r))*(-(v.2/r))=1
      field_simp [rp.ne']
      nlinarith only [rsq]
    nlinarith only [sq,norm_nonneg u]
  have h := (measurePreserving_snd (μ := normal) (ν := normal)).comp
    (standardPair.symm.comp ((invariant (rotate u hu)).comp standardPair))
  convert h using 1
  funext p
  change (v.1*p.2-v.2*p.1)/r = v.1/r*p.2+(-(v.2/r))*p.1
  ring

def slice (v : Point) := {p : Point × Point × Point |
  0<(cross v p.2.1-cross v p.1/normFac)*(cross v p.2.2-cross v p.1/normFac)}

theorem slice_probability {v : Point} (hv : v≠0) :
    triples.real (slice v)=1/2+Real.arcsin (1/3)/Real.pi := by
  let S := {p : ℝ × ℝ × ℝ | 0 < (p.2.1-p.1/normFac)*(p.2.2-p.1/normFac)}
  have ms : MeasurableSet S := by apply measurableSet_lt <;> fun_prop
  have proj := projection_preserves hv
  have prod := proj.prod (proj.prod proj)
  have rp : 0<‖coordinates.symm v‖ := by apply norm_pos_iff.mpr;exact fun h => hv (coordinates.symm.injective h)
  have eqn : (Prod.map (projection v) (Prod.map (projection v) (projection v))) ⁻¹' S = slice v := by
    ext p
    change 0 < (_/_-(_/_)/normFac)*(_/_-(_/_)/normFac) ↔ _
    change _ ↔ 0 < (cross v p.2.1-cross v p.1/normFac)*(cross v p.2.2-cross v p.1/normFac)
    have scaled (x y : ℝ) : x/‖coordinates.symm v‖-(y/‖coordinates.symm v‖)/normFac =
        (x-y/normFac)/‖coordinates.symm v‖ := by ring
    rw [scaled,scaled,div_mul_div_comm,div_pos_iff_of_pos_right (mul_pos rp rp)]
  rw [←eqn]
  exact (congrArg ENNReal.toReal (prod.measure_preimage (s := S) ms.nullMeasurableSet)).trans same_side

def jointSlice := {p : Point × Point × Point × Point | p.2 ∈ slice p.1}

private theorem measurable_jointSlice : MeasurableSet jointSlice := by
  change MeasurableSet {p : Point×Point×Point×Point |
    0 < (cross p.1 p.2.2.1-cross p.1 p.2.1/normFac)*(cross p.1 p.2.2.2-cross p.1 p.2.1/normFac)}
  apply measurableSet_lt
  · exact measurable_const
  · unfold cross
    fun_prop

private theorem joint_probability :
    (pair.prod triples).real jointSlice=1/2+Real.arcsin (1/3)/Real.pi := by
  let t : ℝ := 1/2+Real.arcsin (1/3)/Real.pi
  have positive : 0 ≤ t := by
    dsimp [t]
    positivity [Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤1/3)]
  have nonzero : ∀ᵐ x ∂normal, x≠0 :=
    (gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero).ae_le (volume.ae_ne 0)
  have ae : ∀ᵐ v ∂pair, triples (Prod.mk v ⁻¹' jointSlice) = ENNReal.ofReal t := by
    filter_upwards [(measurePreserving_fst (μ:=normal) (ν:=normal)).quasiMeasurePreserving.ae nonzero] with v hv
    have nv : v≠0 := fun e => hv (congrArg Prod.fst e)
    change triples (slice v)=ENNReal.ofReal t
    dsimp only [t]
    rw [←slice_probability nv];exact (ofReal_measureReal (μ:=triples) (s:=slice v)).symm
  rw [measureReal_def,Measure.prod_apply measurable_jointSlice,lintegral_congr_ae ae,
    lintegral_const,measure_univ,mul_one,ENNReal.toReal_ofReal positive]

private theorem component (a b c : Point) :
    cross (frame (a,b)).1 c - cross (frame (a,b)).1 (frame (a,b)).2 / normFac =
      orient a b c / normFac := by
  let v := (frame (a,b)).1
  have avg : cross v (frame (a,b)).2/normFac =
      (v.1*(a.2+b.2)-v.2*(a.1+b.1))/2 := by
    change (v.1*((a.2+b.2)/normFac)-v.2*((a.1+b.1)/normFac))/normFac = _
    rw [show (v.1*((a.2+b.2)/normFac)-v.2*((a.1+b.1)/normFac))/normFac =
          (v.1*(a.2+b.2)-v.2*(a.1+b.1))/normFac^2 by ring,
      show normFac^2=2 from Real.sq_sqrt (by norm_num)]
  rw [avg]
  unfold cross orient;dsimp [v,frame,midpointDifference,regroup,mix];ring

def supporting := {p : (Point × Point) × Point × Point |
  0 < orient p.1.1 p.1.2 p.2.1 * orient p.1.1 p.1.2 p.2.2}

theorem supporting_probability : four.real supporting=1/2+Real.arcsin (1/3)/Real.pi := by
  let f := (MeasurableEquiv.prodAssoc : (Point×Point)×(Point×Point) ≃ᵐ Point×Point×(Point×Point)) ∘
    Prod.map frame id
  have mp : MeasurePreserving f four (pair.prod triples) :=
    (measurePreserving_prodAssoc pair pair (pair.prod pair)).comp
      (frame_preserves.prod (MeasurePreserving.id _))
  have e : f ⁻¹' jointSlice = supporting := by
    ext p
    rcases p with ⟨⟨a,b⟩,c,d⟩
    change 0 < (cross (frame (a,b)).1 c-cross (frame (a,b)).1 (frame (a,b)).2/normFac)*
      (cross (frame (a,b)).1 d-cross (frame (a,b)).1 (frame (a,b)).2/normFac) ↔ _
    rw [component a b c,component a b d,div_mul_div_comm,
      div_pos_iff_of_pos_right (show 0<normFac*normFac by positivity)]
    rfl
  rw [←e]
  exact (congrArg ENNReal.toReal (mp.measure_preimage (s := jointSlice)
    measurable_jointSlice.nullMeasurableSet)).trans joint_probability

end
end MostLikelyDelaunay.GaussianPlanarEdge
