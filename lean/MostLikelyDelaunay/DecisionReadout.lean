-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.DecisionCell
import MostLikelyDelaunay.IncircleStability

namespace MostLikelyDelaunay.DecisionReadout

open IncirclePolynomial IncircleLinearization IncircleStability DecisionCell

noncomputable def value (k : Shape) (t A B C D : ℝ) :=
  wa k t*A - wb t*B + wc k t*C - D

theorem weight_sum (k : Shape) {t : ℝ} (ht : 0<t) (ht1 : t≤1/4) :
    |wa k t|+|wb t|+|wc k t|+1 ≤ 3 := by
  obtain ⟨ha,hb0,hb,hc0,_⟩ := coefficient_bounds k ht ht1
  have a0 : 0 ≤ wa k t := by have h := (abs_le.mp ha).1; linarith
  have b0 : 0 ≤ wb t := (by linarith : 0 ≤ t/2).trans hb0
  have c0 : 0 ≤ wc k t := (by linarith : 0 ≤ t/2).trans hc0
  have aff : wa k t - wb t + wc k t = 1 := by
    have h : 1+t^2 ≠ 0 := by positivity
    cases k <;> dsimp only [wa,wb,wc] <;> field_simp <;> ring
  rw [abs_of_nonneg a0,abs_of_nonneg b0,abs_of_nonneg c0]
  linarith only [aff,hb,ht1]

theorem normalized_radial (k : Shape) {e : ℝ} (he : e=1 ∨ e= -1) (t : ℝ) (u v w z : Point) :
    (-e/4)*radial east (entry k e) (side e) (fourth e t) u v w z =
    value k t (dot east u) (dot (entry k e) v) (dot (side e) w) (dot (fourth e t) z) := by
  obtain ⟨hO,hA,hB,hC⟩ := cofactors k he t
  have hsign : (-e/2)*orient east (entry k e) (side e) = 1 := by
    rw [hO]; rcases he with rfl | rfl <;> norm_num
  unfold value radial
  rw [← hA,← hB,← hC]
  linear_combination -(dot (fourth e t) z)*hsign

noncomputable def exactTest (k : Shape) (e t : ℝ) (u v w z : Point) :=
  (-e/4)*incircle (east+u) (entry k e+v) (side e+w) (fourth e t+z)

theorem linear_error (k : Shape) {e : ℝ} (he : e=1 ∨ e= -1) (t : ℝ) {u v w z : Point} {r : ℝ}
    (hu : Box r u) (hv : Box r v) (hw : Box r w) (hz : Box r z) (hr : r≤1) :
    |exactTest k e t u v w z - value k t (dot east u) (dot (entry k e) v)
      (dot (side e) w) (dot (fourth e t) z)| ≤ 160*r^2 := by
  obtain ⟨ha,hb,hc,hd⟩ := unit_sites k he t
  rw [← normalized_radial k he,exactTest, ← mul_sub, abs_mul]
  have hh := quadratic_remainder ha hb hc hd hu hv hw hz hr
  have hE : |-e/4| = 1/4 := by rcases he with rfl | rfl <;> norm_num
  rw [hE]
  linarith only [hh]

private theorem four_abs (x y z t : ℝ) : |x-y+z-t|≤|x|+|y|+|z|+|t| := by
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le (x-y) z).trans
    (add_le_add (abs_sub x y) le_rfl)) le_rfl)

private theorem linear_noise (k : Shape) {t : ℝ} (ht : 0<t) (ht1 : t≤1/4)
    {a b c d A B C D σ ρ : ℝ} (ha : |a-σ*A|≤ρ) (hb : |b-σ*B|≤ρ)
    (hc : |c-σ*C|≤ρ) (hd : |d-σ*D|≤ρ) :
    |value k t a b c d - σ*value k t A B C D|≤3*ρ := by
  have sep : value k t a b c d - σ*value k t A B C D =
      wa k t*(a-σ*A) - wb t*(b-σ*B) + wc k t*(c-σ*C) - (d-σ*D) := by unfold value; ring
  rw [sep]
  apply (four_abs _ _ _ _).trans
  simp only [abs_mul]
  have br := add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg (wa k t)))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg (wb t)))) (mul_le_mul_of_nonneg_left hc (abs_nonneg (wc k t)))) hd
  have hr0 := (abs_nonneg _).trans hd
  exact br.trans (by nlinarith only [mul_le_mul_of_nonneg_right (weight_sum k ht ht1) hr0])

theorem comparison (k : Shape) {e : ℝ} (he : e=1 ∨ e= -1) {t : ℝ} (ht : 0<t) (ht1 : t≤1/4)
    {u v w z : Point} {r : ℝ} (hu : Box r u) (hv : Box r v) (hw : Box r w) (hz : Box r z) (hr : r≤1)
    {A B C D σ ρ : ℝ} (hσ : 0<σ)
    (ha : |dot east u-σ*A|≤ρ) (hb : |dot (entry k e) v-σ*B|≤ρ)
    (hc : |dot (side e) w-σ*C|≤ρ) (hd : |dot (fourth e t) z-σ*D|≤ρ)
    : |exactTest k e t u v w z/σ-value k t A B C D| ≤ (160*r^2+3*ρ)/σ := by
  let Y := exactTest k e t u v w z
  let X := value k t A B C D
  let S := value k t (dot east u) (dot (entry k e) v) (dot (side e) w) (dot (fourth e t) z)
  have first : |Y-S|≤160*r^2 := linear_error k he t hu hv hw hz hr
  have second : |S-σ*X|≤3*ρ := linear_noise k ht ht1 ha hb hc hd
  have bnd : |Y-σ*X|≤160*r^2+3*ρ :=
    (abs_sub_le _ S _).trans (add_le_add first second)
  change |Y/σ-X| ≤ _
  rw [show Y/σ-X = (Y-σ*X)/σ by field_simp,abs_div,abs_of_pos hσ]
  exact div_le_div_of_nonneg_right bnd hσ.le

theorem sign_agreement (k : Shape) {e : ℝ} (he : e=1 ∨ e= -1) {t : ℝ} (ht : 0<t) (ht1 : t≤1/4)
    {u v w z : Point} {r : ℝ} (hu : Box r u) (hv : Box r v) (hw : Box r w) (hz : Box r z) (hr : r≤1)
    {A B C D σ ρ τ : ℝ} (hσ : 0<σ)
    (ha : |dot east u-σ*A|≤ρ) (hb : |dot (entry k e) v-σ*B|≤ρ)
    (hc : |dot (side e) w-σ*C|≤ρ) (hd : |dot (fourth e t) z-σ*D|≤ρ)
    (budget : 160*r^2 + 3*ρ ≤ σ*τ) (away : τ < |value k t A B C D|) :
    |exactTest k e t u v w z/σ - value k t A B C D|≤τ ∧
    (0 < exactTest k e t u v w z ↔ 0 < value k t A B C D) := by
  let Y := exactTest k e t u v w z
  let X := value k t A B C D
  have diff : |Y/σ-X| ≤ τ :=
    (comparison k he ht ht1 hu hv hw hz hr hσ ha hb hc hd).trans
      ((div_le_iff₀ hσ).2 (by linarith only [budget]))
  refine ⟨diff,?_⟩
  change 0<Y ↔ 0<X
  change τ < |X| at away
  obtain ⟨lo,hi⟩ := abs_le.mp diff
  by_cases hx : 0<X
  · simp only [hx,iff_true]
    rw [abs_of_pos hx] at away
    exact (div_pos_iff_of_pos_right hσ).1 (by linarith)
  · simp only [hx,iff_false]
    rw [abs_of_nonpos (le_of_not_gt hx)] at away
    exact fun h => (not_lt_of_ge (by linarith : Y/σ≤0)) (div_pos h hσ)

theorem cycle_readout {ι : Type*} (g : CellTests.LinearCycle ι) (q : ι) (x : CellTests.CycleNoise ι)
    (k : Shape) (t : ℝ) (ha : g.a q=wa k t) (hb : g.b q=wb t) (hc : g.c q=wc k t) :
    value k t (x.1.1 q) (-x.1.1 (g.predecessor q)) (x.1.2 q) (x.2 q-g.field q) = g.value x q := by
  unfold value CellTests.LinearCycle.value
  rw [ha,hb,hc]
  ring

theorem bridge_readout {ι β : Type*} (h : BlockLaw.Bridges ι β) (j : β) (x : BlockLaw.Shared ι)
    (r : ℝ × ℝ) (t : ℝ) (ha : h.a j=wa .corner t) (hb : h.b j=wb t) (hc : h.c j=wc .corner t) :
    value .corner t r.1 (-x.2 (h.left j)) (-x.2 (h.right j)) r.2 = BlockLaw.bridgeValue h j x r := by
  unfold value BlockLaw.bridgeValue
  rw [ha,hb,hc]
  ring

end MostLikelyDelaunay.DecisionReadout
