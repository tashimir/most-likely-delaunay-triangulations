-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.GaussianFourHull
import MostLikelyDelaunay.HullRoundShift

open MeasureTheory ProbabilityTheory

namespace MostLikelyDelaunay.RemarksPerturbation
open IncirclePolynomial StabilityFaces StabilityGeneric TypeClassifier
open Reduction GaussianFour GaussianFourEvent GaussianFourGeometry
open GaussianShift LineDensity LinePath

noncomputable section

theorem noCollinear {p : Sites (Fin 4)} (h0 : area p 0 1 2 ≠ 0) (h1 : area p 0 1 3 ≠ 0)
    (h2 : area p 0 2 3 ≠ 0) (h3 : area p 1 2 3 ≠ 0) : NoCollinear p := by
  intro a b c hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | (intro z
       simp only [area, orient, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at z h0 h1 h2 h3
       first
         | exact h0 (by linear_combination z) | exact h0 (by linear_combination -z)
         | exact h1 (by linear_combination z) | exact h1 (by linear_combination -z)
         | exact h2 (by linear_combination z) | exact h2 (by linear_combination -z)
         | exact h3 (by linear_combination z) | exact h3 (by linear_combination -z))

theorem noCocircular {p : Sites (Fin 4)} (h : test p 0 1 2 3 ≠ 0) : NoCocircular p := by
  intro a b c d hab hac had hbc hbd hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
    | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
    | (intro z
       simp only [test, incircle, orient, normSq, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
         Fin.isValue] at z h
       first | exact h (by linear_combination z) | exact h (by linear_combination -z))

def StrictlyInside (A B C D : Point) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ D = a • A + b • B + c • C

private theorem separated {A B : Point} (C : Point) (nd : orient A B C ≠ 0) : 0 < normSq (A - B) := by
  unfold normSq
  simp only [Prod.fst_sub, Prod.snd_sub]
  by_contra! le
  have s1 : (A.1 - B.1)^2 = 0 := by nlinarith [sq_nonneg (A.1 - B.1), sq_nonneg (A.2 - B.2)]
  have s2 : (A.2 - B.2)^2 = 0 := by nlinarith [sq_nonneg (A.1 - B.1), sq_nonneg (A.2 - B.2)]
  have e1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s1)
  have e2 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp s2)
  apply nd
  unfold orient
  rw [← e1, ← e2]
  ring

theorem inside_type {p : Sites (Fin 4)} (nd : orient (p 0) (p 1) (p 2) ≠ 0)
    (inside : StrictlyInside (p 0) (p 1) (p 2) (p 3)) :
    NoCollinear p ∧ NoCocircular p ∧ classify p = some centreFaces := by
  obtain ⟨a, b, c, ha, hb, hc, sum, hD⟩ := inside
  obtain rfl : c = 1 - a - b := by linarith
  have hx : (p 3).1 = a * (p 0).1 + b * (p 1).1 + (1 - a - b) * (p 2).1 := by
    have h := congrArg Prod.fst hD
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
    exact h
  have hy : (p 3).2 = a * (p 0).2 + b * (p 1).2 + (1 - a - b) * (p 2).2 := by
    have h := congrArg Prod.snd hD
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h
    exact h
  set O := orient (p 0) (p 1) (p 2) with hO
  set Q := a * b * normSq (p 0 - p 1) + a * (1 - a - b) * normSq (p 0 - p 2) +
    b * (1 - a - b) * normSq (p 1 - p 2) with hQ
  have qpos : 0 < Q := by
    have s := separated (p 2) nd
    have s2 : 0 ≤ normSq (p 0 - p 2) := by unfold normSq; positivity
    have s3 : 0 ≤ normSq (p 1 - p 2) := by unfold normSq; positivity
    have := mul_pos (mul_pos ha hb) s
    have := mul_nonneg (mul_nonneg ha.le hc.le) s2
    have := mul_nonneg (mul_nonneg hb.le hc.le) s3
    rw [hQ]
    linarith
  have a012 : area p 0 1 2 = O := rfl
  have a123 : area p 1 2 3 = a * O := by simp only [area, hO, orient, hx, hy]; ring
  have a023 : area p 0 2 3 = -(b * O) := by simp only [area, hO, orient, hx, hy]; ring
  have a013 : area p 0 1 3 = (1 - a - b) * O := by simp only [area, hO, orient, hx, hy]; ring
  have t0123 : test p 0 1 2 3 = O * Q := by
    simp only [test, hQ, hO, incircle, orient, normSq, Prod.fst_sub, Prod.snd_sub, hx, hy]; ring
  have K : 0 < O ^ 2 * Q := mul_pos (sq_pos_of_ne_zero nd) qpos
  have col : NoCollinear p := noCollinear (by rw [a012]; exact nd)
    (by rw [a013]; exact mul_ne_zero hc.ne' nd)
    (by rw [a023]; exact neg_ne_zero.mpr (mul_ne_zero hb.ne' nd))
    (by rw [a123]; exact mul_ne_zero ha.ne' nd)
  have circ : NoCocircular p := noCocircular (by rw [t0123]; exact mul_ne_zero nd qpos.ne')
  have w0 : 0 < weight p 0 := by
    rw [show weight p 0 = area p 1 2 3 * test p 0 1 2 3 from rfl, a123, t0123]
    nlinarith [mul_pos ha K]
  have w1 : 0 < weight p 1 := by
    rw [show weight p 1 = -area p 0 2 3 * test p 0 1 2 3 from rfl, a023, t0123]
    nlinarith [mul_pos hb K]
  have w2 : 0 < weight p 2 := by
    rw [show weight p 2 = area p 0 1 3 * test p 0 1 2 3 from rfl, a013, t0123]
    nlinarith [mul_pos hc K]
  have w3 : ¬ 0 < weight p 3 := by
    rw [show weight p 3 = -area p 0 1 2 * test p 0 1 2 3 from rfl, a012, t0123]
    nlinarith
  have weights : mask p = {0, 1, 2} := by
    ext i
    fin_cases i <;> simp [mask, w0, w1, w2, w3]
  refine ⟨col, circ, ?_⟩
  rw [chosen col circ, weights]
  exact congrArg some (by decide +kernel)

def gap (m : Sites (Fin 4)) : ℝ := ∑ i, normSq (m i - GridCurves.realPoint (centres i))

private theorem positive_area (u1 u2 u3 u4 u5 u6 w : ℝ) (hw : 0 ≤ w)
    (h : u1^2+u2^2+u3^2+u4^2+u5^2+u6^2 + w < 0.23^2) :
    0 < (2+u3-u1)*(2+u6-u2) - (u4-u2)*(1+u5-u1) := by
  nlinarith [sq_nonneg (u1-1/8), sq_nonneg (u2-1/16), sq_nonneg (u3+1/8), sq_nonneg (u4-1/16),
    sq_nonneg (u6+1/8), sq_nonneg (u3-u1+u6-u2), sq_nonneg (u3+u1), sq_nonneg (u6+u2),
    sq_nonneg (u4-u2-u5+u1), sq_nonneg (u4+u2), sq_nonneg (u5+u1)]

theorem orient_pos {m : Sites (Fin 4)} (close : gap m < 0.23^2) : 0 < orient (m 0) (m 1) (m 2) := by
  have g : gap m = ((m 0).1+1)^2 + ((m 0).2+1)^2 + ((m 1).1-1)^2 + ((m 1).2+1)^2 +
      (m 2).1^2 + ((m 2).2-1)^2 + normSq (m 3) := by
    simp [gap, Fin.sum_univ_four, normSq, centres, GridCurves.realPoint]
    ring
  have key := positive_area ((m 0).1+1) ((m 0).2+1) ((m 1).1-1) ((m 1).2+1) (m 2).1 ((m 2).2-1)
    (normSq (m 3)) (by unfold normSq; positivity) (by rw [g] at close; linarith)
  have e : orient (m 0) (m 1) (m 2) = (2+((m 1).1-1)-((m 0).1+1))*(2+((m 2).2-1)-((m 0).2+1)) -
      (((m 1).2+1)-((m 0).2+1))*(1+(m 2).1-((m 0).1+1)) := by unfold orient; ring
  rw [e]; exact key

theorem gap_nonneg (m : Sites (Fin 4)) : 0 ≤ gap m :=
  Finset.sum_nonneg fun _ _ => by unfold normSq; positivity

def moved (m : Sites (Fin 4)) (x : Vector 8) (i : Fin 4) : Point :=
  ((m i).1 + 20 * (raw x i).1, (m i).2 + 20 * (raw x i).2)

def movedEvent (m : Sites (Fin 4)) (T : Faces 4) : Set (Vector 8) := {x | classify (moved m x) = some T}

def offset (m : Sites (Fin 4)) : Vector 8 :=
  ![((m 0).1 + 1)/20, ((m 0).2 + 1)/20, ((m 1).1 - 1)/20, ((m 1).2 + 1)/20,
    (m 2).1/20, ((m 2).2 - 1)/20, (m 3).1/20, (m 3).2/20]

private theorem moved_eq (m : Sites (Fin 4)) (x : Vector 8) : moved m x = actual (x + offset m) := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [moved, actual, raw, offset, centres] <;> ring

private theorem actual_meas (T : Faces 4) : MeasurableSet (actualEvent T) := by
  let : MeasurableSpace (Option (Faces 4)) := ⊤
  let : MeasurableSingletonClass (Option (Faces 4)) := ⟨fun _ => trivial⟩
  have h : Measurable fun x : Vector 8 => actual x := by
    refine Measurable.of_eval fun i => ?_
    unfold actual raw
    exact ((measurable_const.add (measurable_const.mul (measurable_pi_apply _))).prodMk
      (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))
  exact (TypeClassifier.measurable.comp h) (measurableSet_singleton (some T))

private theorem moved_law (m : Sites (Fin 4)) (T : Faces 4) :
    (base 8).real (movedEvent m T) = (joint (offset m) 1).real (actualEvent T) := by
  have shiftMap := Measure.pi_map_pi (μ := fun _ : Fin 8 => gaussianReal 0 1)
    (f := fun i (x : ℝ) => x + offset m i) (fun i => (measurable_id.add_const _).aemeasurable)
  simp_rw [gaussianReal_map_add_const, zero_add] at shiftMap
  change _ = (Measure.pi (fun i => gaussianReal (offset m i) 1)).real (actualEvent T)
  rw [← shiftMap]
  simp only [measureReal_def, Measure.map_apply
    (show Measurable (fun (x : Vector 8) i => x i + offset m i) by fun_prop) (actual_meas _)]
  congr 2
  ext x
  change classify (moved m x) = some T ↔ classify (actual (x + offset m)) = some T
  rw [moved_eq]

theorem type_shift (m : Sites (Fin 4)) (T : Faces 4) :
    |(base 8).real (movedEvent m T) - (base 8).real (actualEvent T)| ≤
      Real.sqrt (Real.exp (gap m / 400) - 1) / 2 := by
  rw [moved_law]
  have e : energy (offset m) = gap m / 400 := by
    simp [energy, offset, gap, normSq, Fin.sum_univ_succ, centres, GridCurves.realPoint]
    ring
  rw [← e]
  exact HullRoundShift.event_shift (offset m) (actual_meas T)

theorem cost_le_linear {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 400) :
    Real.sqrt (Real.exp (g / 400) - 1) / 2 ≤ Real.sqrt g / 40 * (1 + g / 800) := by
  have e0 : 0 ≤ g / 400 := by positivity
  have t := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := g / 400)
    (by rw [abs_of_nonneg e0]; linarith))).2
  have up : Real.exp (g / 400) - 1 ≤ (Real.sqrt g / 20 * (1 + g / 800)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt h0]
    nlinarith [mul_nonneg (mul_nonneg h0 h0) h0]
  have root := Real.sqrt_le_sqrt up
  rw [Real.sqrt_sq (by positivity)] at root
  linarith

theorem cost_lt {g : ℝ} (h0 : 0 ≤ g) (h : g < 0.23^2) :
    Real.sqrt (Real.exp (g / 400) - 1) / 2 < 0.0058 := by
  have e0 : 0 ≤ g / 400 := by positivity
  have t := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := g / 400)
    (by rw [abs_of_nonneg e0]; linarith))).2
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).2
  apply (Real.sqrt_lt' (by norm_num)).2
  nlinarith

private theorem above {x y e : ℝ} (hx : 0.1039 ≤ x) (he : |y - x| ≤ e) (hs : e < 0.0058) :
    0.0981 < y := by
  have h := (abs_le.mp he).1
  norm_num at hx hs h ⊢
  linarith

private theorem below {x y e : ℝ} (hx : x ≤ 0.0920) (he : |y - x| ≤ e) (hs : e < 0.0058) :
    y < 0.0978 := by
  have h := (abs_le.mp he).2
  norm_num at hx hs h ⊢
  linarith

theorem remark (m : Sites (Fin 4)) (close : gap m < 0.23^2)
    (inside : StrictlyInside (m 0) (m 1) (m 2) (m 3)) :
    (NoCollinear m ∧ NoCocircular m ∧ classify m = some centreFaces) ∧
    (∀ T, |(base 8).real (movedEvent m T) - (base 8).real (actualEvent T)| ≤
      Real.sqrt (Real.exp (gap m / 400) - 1) / 2) ∧
    Real.sqrt (Real.exp (gap m / 400) - 1) / 2 ≤ Real.sqrt (gap m) / 40 * (1 + gap m / 800) ∧
    Real.sqrt (Real.exp (gap m / 400) - 1) / 2 < 0.0058 ∧
    ∀ S : Finset (Fin 4),
      (S.card = 2 → 0.0981 < (base 8).real (movedEvent m (encode S))) ∧
      (S.card = 3 → (base 8).real (movedEvent m (encode S)) < 0.0978) := by
  have g0 := gap_nonneg m
  have small := cost_lt g0 close
  refine ⟨inside_type (orient_pos close).ne' inside, type_shift m, cost_le_linear g0
    (by norm_num at close; linarith), small, fun S => ⟨fun two => ?_, fun three => ?_⟩⟩
  · have floor := GaussianFourSites.bounds S (Or.inl two)
    dsimp only at floor
    split_ifs at floor
    all_goals first | omega | exact above floor.1 (type_shift m (encode S)) small
  · have ceil := GaussianFourSites.bounds S (Or.inr three)
    dsimp only at ceil
    split_ifs at ceil
    all_goals first | omega | exact below ceil.2 (type_shift m (encode S)) small

theorem remark_hull (m : Sites (Fin 4)) (close : gap m < 0.23^2) {p : Sites (Fin 4)} {T : Faces 4}
    (g : classify p = some T) :
    let value := (base 8).real (movedEvent m T)
    ((GaussianFourHull.vertices p).card = 4 ∧ 0.0981 < value) ∨
      ((GaussianFourHull.vertices p).card = 3 ∧ value < 0.0978) := by
  have small := cost_lt (gap_nonneg m) close
  rcases GaussianFourHull.hull_type_probability g with ⟨c, b, _⟩ | ⟨c, _, b⟩
  · exact Or.inl ⟨c, above b (type_shift m T) small⟩
  · exact Or.inr ⟨c, below b (type_shift m T) small⟩

end
end MostLikelyDelaunay.RemarksPerturbation
