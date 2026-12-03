-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullEvents
import MostLikelyDelaunay.HullProductRegion
import MostLikelyDelaunay.HullAntiConcentration

set_option maxHeartbeats 700000

namespace MostLikelyDelaunay.HullGaussianRegion
open scoped NNReal

open Set MeasureTheory ProbabilityTheory IncirclePolynomial HullAntiConcentration
open HullGeometry HullProductRegion HullCalibration

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

abbrev Label (A I : Type*) := A ⊕ (I ⊕ Unit)

noncomputable def location (fixed : A → Point) (cen : I → Point) (s : I → ℝ)
    (o : Point) (z : (I → Point) × Point) : Label A I → Point
  | .inl j => fixed j
  | .inr (.inl i) => cen i + s i • z.1 i
  | .inr (.inr _) => o + z.2

noncomputable def target (S : Finset I) : Finset (Label A I) :=
  Finset.univ.disjSum (S.disjSum ∅)

noncomputable def labelEvent (fixed : A → Point) (cen : I → Point) (s : I → ℝ)
    (o : Point) (S : Finset I) : Set ((I → Point) × Point) :=
  {z | ∀ j : Label A I, j ∈ target S ↔ location fixed cen s o z j ∉
    convexHull ℝ (range fun k : {k : Label A I // k ≠ j}=> location fixed cen s o z k)}

private theorem label_meas (fixed : A → Point) (cen : I → Point) (s : I → ℝ)
    (o : Point) (S : Finset I) : MeasurableSet (labelEvent fixed cen s o S) := by
  have cont : Continuous (location fixed cen s o) := continuous_pi (fun j=>by
    cases j with
    | inl j => exact continuous_const
    | inr j => cases j with
      | inl i => change Continuous (fun z : (I→Point) × Point => cen i+s i • z.1 i); fun_prop
      | inr _ => exact continuous_const.add continuous_snd)
  exact (HullEvents.labels_event (target (A:=A) S)).preimage cont.measurable

noncomputable def crosses (a b c : Point) (s : ℝ) : Set Point :=
  {z | orient a b (c+s • z)<0}

noncomputable def randomCap (a b c o : Point) (s : ℝ) : Set (Point × Point) :=
  {z | o + z.2 ∈ convexHull ℝ ({a,b,c+s • z.1}:Set Point)}

private theorem crossing_meas (a b c : Point) (s : ℝ) : MeasurableSet (crosses a b c s) := by
  apply measurableSet_lt _ measurable_const
  unfold orient; fun_prop

private theorem random_cap_meas (a b c o : Point) (s : ℝ) : MeasurableSet (randomCap a b c o s) := by
  have f : Continuous (fun z : Point×Point => (c+s • z.1,o+z.2)) := by fun_prop
  exact (HullEvents.cap_event a b).preimage f.measurable

private theorem crossing_positive (a b c : Point) (s : ℝ) (hs : 0<s) (ab : a ≠ b) :
    0 < standardPair.real (crosses a b c s) := by
  let r := squareNN (-(b.2-a.2)*s)+squareNN ((b.1-a.1)*s)
  have hr : r≠0 := by
    intro h; have k := congrArg (fun z : ℝ≥0 => (z:ℝ)) h
    change (-(b.2-a.2)*s)^2+((b.1-a.1)*s)^2=0 at k
    have e := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp k
    simp [hs.ne'] at e
    exact ab (Prod.ext (by linarith [e.2]) (by linarith [e.1]))
  have law := orientation_law a b c s
  have pre : crosses a b c s = (fun z=>orient a b (c+s • z)) ⁻¹' Iio (0:ℝ) := rfl
  rw [pre,←map_measureReal_apply_of_aemeasurable law.aemeasurable measurableSet_Iio,law.map_eq]
  apply ENNReal.toReal_pos _ (measure_lt_top _ _).ne
  intro zero; have e := gaussianReal_absolutelyContinuous' (orient a b c) hr zero
  simp at e

theorem fixed_vertex_probability (fixed : A→Point) (a b cen : I→Point) (s : I→ℝ)
    (positive : ∀ i,0<s i) (distinct : ∀ i,a i≠b i) (o : Point) (S : Finset I)
    (bad : Set (I→Point)) (hbad : MeasurableSet bad)
    (sections : ∀ z ∉ bad, standardPair.real (Prod.mk z ⁻¹' labelEvent fixed cen s o S) =
      mask S (fun i=>crosses (a i) (b i) (cen i) (s i)) z *
      (standardPair.real {y | o+y∈convexHull ℝ (range fixed)} +
       ∑ i∈S,standardPair.real (Prod.mk (z i) ⁻¹' randomCap (a i) (b i) (cen i) o (s i)))) :
    let μ := fun _ : I => standardPair
    let E := fun i=>crosses (a i) (b i) (cen i) (s i)
    let W := fun i=> (∫ z in E i, standardPair.real (Prod.mk z ⁻¹' randomCap (a i) (b i) (cen i) o (s i))
                      ∂standardPair)/standardPair.real (E i)
    |((Measure.pi μ).prod standardPair).real (labelEvent fixed cen s o S) -
       pattern S (fun i=>standardPair.real (E i)) *
         (standardPair.real {y | o+y∈convexHull ℝ (range fixed)} + ∑ i∈S,W i)| ≤
      (S.card+2:ℝ)*(Measure.pi μ).real bad := by
  let : IsProbabilityMeasure standardPair := inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  exact joint_region_error _ _ _ (fun i=>crossing_meas ..) _ (fun i=>random_cap_meas ..)
    (fun i=>crossing_positive _ _ _ _ (positive i) (distinct i)) _ S _ (label_meas ..) bad hbad sections

end MostLikelyDelaunay.HullGaussianRegion
