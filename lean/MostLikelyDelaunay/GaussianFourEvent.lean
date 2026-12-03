-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.GaussianShift

namespace MostLikelyDelaunay.GaussianFourEvent
open MeasureTheory ProbabilityTheory IncirclePolynomial Reduction TypeClassifier
open LineDensity LinePath GaussianShift GaussianFour

noncomputable section

private def changeFrame (k : ℝ) (u : Point) (p : Point) : Point := (k*p.1+u.1,k*p.2+u.2)

private theorem area_frame (k : ℝ) (u a b c : Point) :
    orient (changeFrame k u a) (changeFrame k u b) (changeFrame k u c) = k^2*orient a b c := by
  unfold changeFrame orient;ring

private theorem test_frame (k : ℝ) (u a b c d : Point) :
    incircle (changeFrame k u a) (changeFrame k u b) (changeFrame k u c) (changeFrame k u d) =
      k^4*incircle a b c d := by unfold changeFrame incircle orient normSq;ring

private theorem pos_scale {k : ℝ} (pos : 0<k) (x : ℝ) :
    QuantileSigns.sign (k*x) = QuantileSigns.sign x := by
  have h : k*x<0 ↔ x<0 := by rw [mul_neg_iff]; simp [pos,pos.not_gt]
  simp [QuantileSigns.sign,h,pos.ne']

theorem classifier_frame {n : ℕ} (p : Fin n → Point) {k : ℝ} (hk : k≠0) (u : Point) :
    classify (fun i => changeFrame k u (p i)) = classify p := by
  apply congrArg fromSigns
  apply Prod.ext
  · funext a b c
    exact (congrArg _ (area_frame k u (p a) (p b) (p c))).trans (pos_scale (sq_pos_of_ne_zero hk) _)
  · funext a b c j
    exact (congrArg _ (test_frame k u (p a) (p b) (p c) (p j))).trans (pos_scale (by positivity : 0<k^4) _)

def raw (x : Vector 8) (i : Fin 4) : Point :=
  (x ⟨2*i.val,by omega⟩,x ⟨2*i.val+1,by omega⟩)

def actual (x : Vector 8) (i : Fin 4) : Point :=
  ((centres i).1+20*(raw x i).1,(centres i).2+20*(raw x i).2)

def event (T : Faces 4) : Set (Vector 8) := {x | classify (raw x) = some T}
def actualEvent (T : Faces 4) : Set (Vector 8) := {x | classify (actual x) = some T}

private theorem measurable_event (T : Faces 4) : MeasurableSet (event T) := by
  let : MeasurableSpace (Option (Faces 4)) := ⊤
  let : MeasurableSingletonClass (Option (Faces 4)) := ⟨fun _ => trivial⟩
  exact (TypeClassifier.measurable.comp (Measurable.of_eval fun _ =>
    (measurable_pi_apply _).prodMk (measurable_pi_apply _))) (measurableSet_singleton (some T))

private theorem even_event (T : Faces 4) : (fun x : Vector 8 => -x) ⁻¹' event T = event T := by
  ext x
  change classify (raw (-x)) = some T ↔ classify (raw x) = some T
  have e : raw (-x) = fun i => changeFrame (-1) (0,0) (raw x i) := by
    funext i; simp [raw,changeFrame]
  rw [e,classifier_frame _ (by norm_num)]

private abbrev d : Vector 8 := fun i => shift i

private theorem frame (x : Vector 8) : actual x = fun i => changeFrame 20 (0,-1/4) (raw (x+d) i) := by
  funext i
  fin_cases i <;> apply Prod.ext <;> norm_num [actual,changeFrame,raw,d,shift,centres] <;> ring

private theorem recenter (T : Faces 4) : (base 8).real (actualEvent T) = (joint d 1).real (event T) := by
  have shiftMap := Measure.pi_map_pi (μ := fun _ : Fin 8 => gaussianReal 0 1)
    (f := fun i (x : ℝ) => x+d i) (fun i => (measurable_id.add_const _).aemeasurable)
  simp_rw [gaussianReal_map_add_const,zero_add] at shiftMap
  change _ = (Measure.pi (fun i => gaussianReal (d i) 1)).real (event T)
  rw [←shiftMap]
  simp only [measureReal_def,Measure.map_apply (show Measurable (fun (x : Vector 8) i => x i+d i) by fun_prop)
    (measurable_event _)]
  congr 2
  ext x
  change classify (actual x) = some T ↔ classify (raw (x+d)) = some T
  rw [frame x,classifier_frame _ (by norm_num)]

theorem transfer (T : Faces 4) :
    |(base 8).real (actualEvent T) - (base 8).real (event T)| ≤
      Real.sqrt (Real.cosh (19/1600) - 1) / 2 := by
  rw [recenter]
  have bound := GaussianShift.even_event d (measurable_event T) (even_event T)
  have energy_eq : energy d = (19/1600 : ℝ) := by
    norm_num [energy,d,shift,Fin.sum_univ_succ]
  rwa [energy_eq] at bound

theorem intervals_from_coincident (T : Faces 4) (convex : Bool)
    (baseline : (base 8).real (event T) = if convex then Real.arcsin (1/3)/Real.pi else
      1/4-3/2*(Real.arcsin (1/3)/Real.pi)) :
    if convex then 0.1039 ≤ (base 8).real (actualEvent T) ∧ (base 8).real (actualEvent T) ≤ 0.1124
    else 0.0835 ≤ (base 8).real (actualEvent T) ∧ (base 8).real (actualEvent T) ≤ 0.0920 := by
  apply intervals
  rw [←baseline]
  exact transfer T

end
end MostLikelyDelaunay.GaussianFourEvent
