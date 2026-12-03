-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.IncircleLinearization
import MostLikelyDelaunay.CandidateScales

namespace MostLikelyDelaunay.DecisionCell

open IncirclePolynomial IncircleLinearization

inductive Shape | corner | straight

noncomputable def east : Point := (1,0)
noncomputable def entry (shape : Shape) (e : ℝ) : Point :=
  match shape with | .corner => (0,-e) | .straight => (-1,0)
noncomputable def side (e : ℝ) : Point := (0,e)
noncomputable def fourth (e t : ℝ) : Point := ((1-t^2)/(1+t^2), e*2*t/(1+t^2))

noncomputable def wa (shape : Shape) (t : ℝ) : ℝ :=
  match shape with | .corner => (1-t^2)/(1+t^2) | .straight => (1-t)/(1+t^2)
noncomputable def wb (t : ℝ) : ℝ := t*(1-t)/(1+t^2)
noncomputable def wc (shape : Shape) (t : ℝ) : ℝ :=
  match shape with | .corner => t*(1+t)/(1+t^2) | .straight => 2*t/(1+t^2)

private theorem den (t : ℝ) : 0 < 1+t^2 := by positivity

theorem unit_sites (shape : Shape) {e : ℝ} (he : e=1 ∨ e= -1) (t : ℝ) :
    normSq east=1 ∧ normSq (entry shape e)=1 ∧ normSq (side e)=1 ∧ normSq (fourth e t)=1 := by
  rcases he with rfl | rfl <;> cases shape <;>
    norm_num [normSq,east,entry,side,fourth] <;> field_simp [ne_of_gt (den t)] <;> ring

theorem cofactors (shape : Shape) {e : ℝ} (he : e=1 ∨ e= -1) (t : ℝ) :
    orient east (entry shape e) (side e) = -2*e ∧
    (-e/2)*orient (entry shape e) (side e) (fourth e t) = wa shape t ∧
    (-e/2)*orient east (side e) (fourth e t) = wb t ∧
    (-e/2)*orient east (entry shape e) (fourth e t) = wc shape t := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals rcases he with rfl | rfl <;> cases shape <;>
    norm_num [orient,east,entry,side,fourth,wa,wb,wc] <;>
    field_simp [ne_of_gt (den t)] <;> ring

theorem derivative (shape : Shape) {e : ℝ} (he : e=1 ∨ e= -1) (t : ℝ) (u v w z : Point) :
    let a := east
    let b := entry shape e
    let c := side e
    let d := fourth e t
    HasDerivAt (fun h => (-e/4)*incircle (displaced a u h) (displaced b v h)
      (displaced c w h) (displaced d z h))
      (wa shape t*dot a u - wb t*dot b v + wc shape t*dot c w - dot d z) 0 := by
  dsimp only
  obtain ⟨ha,hb,hc,hd⟩ := unit_sites shape he t
  obtain ⟨hO,hA,hB,hC⟩ := cofactors shape he t
  have hsign : (-e/2)*orient east (entry shape e) (side e) = 1 := by
    rw [hO]
    rcases he with rfl | rfl <;> norm_num
  have Q := (IncircleLinearization.derivative _ _ _ _ u v w z ha hb hc hd).const_mul (-e/4)
  convert Q using 1
  rw [← hA, ← hB, ← hC]
  unfold radial
  linear_combination dot (fourth e t) z * hsign

theorem coefficient_bounds (shape : Shape) {t : ℝ} (ht : 0<t) (hmax : t≤1/4) :
    |wa shape t-1| ≤ 2*t ∧ t/2 ≤ wb t ∧ wb t ≤ 2*t ∧
    t/2 ≤ wc shape t ∧ wc shape t ≤ 2*t := by
  have h1 : t ≤ 1 := by linarith
  have hs := mul_le_mul_of_nonneg_left h1 ht.le
  have ht2 := mul_le_mul_of_nonneg_left hmax ht.le
  have ht3 := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith only [hs]) ht.le
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,?_,?_,?_⟩
  all_goals cases shape <;> dsimp only [wa,wb,wc]
  all_goals first
    | apply le_sub_iff_add_le.mpr; apply (le_div_iff₀ (den t)).2
    | apply sub_le_iff_le_add.mpr; apply (div_le_iff₀ (den t)).2
    | apply (le_div_iff₀ (den t)).2
    | apply (div_le_iff₀ (den t)).2
  all_goals nlinarith only [ht,hs,ht2,ht3,sq_nonneg t, mul_pos ht (sq_pos_of_pos ht)]

theorem in_range {t s : ℝ} (hs : 0<s) (hst : s≤t) (ht : t≤1/4) :
    CandidateScales.InRange
      ⟨wa .corner t, wb t, wc .corner t, wa .corner s, wb s, wc .corner s⟩ 2 t s := by
  obtain ⟨ha,hb0,hb,hc0,hc⟩ := coefficient_bounds .corner (hs.trans_le hst) ht
  obtain ⟨ha',hb0',hb',hc0',hc'⟩ := coefficient_bounds .corner hs (hst.trans ht)
  have hpos : 0 ≤ wb t := (by linarith : 0 ≤ t/2).trans hb0
  exact ⟨ha,(abs_of_nonneg hpos).le.trans hb,hc0,hc,ha',hb0',hb',hc0',hc'⟩

end MostLikelyDelaunay.DecisionCell
