-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.IncircleLinearization
import Mathlib.Tactic.Linarith

namespace MostLikelyDelaunay.IncircleStability

open IncirclePolynomial IncircleLinearization

def Box (r : ℝ) (p : Point) := |p.1| ≤ r ∧ |p.2| ≤ r

private noncomputable def cross (p q : Point) : ℝ := p.1*q.2-p.2*q.1

theorem unit_box {p : Point} (hp : normSq p=1) : Box 1 p := by
  unfold normSq at hp
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_one⟩

private theorem sub_box {p q : Point} {r s : ℝ} (hp : Box r p) (hq : Box s q) : Box (r+s) (p-q) := by
  exact ⟨(abs_sub _ _).trans (add_le_add hp.1 hq.1), (abs_sub _ _).trans (add_le_add hp.2 hq.2)⟩

private theorem add_box {p q : Point} {r s : ℝ} (hp : Box r p) (hq : Box s q) : Box (r+s) (p+q) := by
  exact ⟨(abs_add_le _ _).trans (add_le_add hp.1 hq.1), (abs_add_le _ _).trans (add_le_add hp.2 hq.2)⟩

private theorem prod_bound {x y r s : ℝ} (hx : |x|≤r) (hy : |y|≤s) : |x*y|≤r*s := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem dot_bound {p q : Point} {r s : ℝ} (hp : Box r p) (hq : Box s q) :
    |dot p q|≤2*(r*s) := by
  unfold dot
  exact (abs_add_le _ _).trans ((add_le_add (prod_bound hp.1 hq.1) (prod_bound hp.2 hq.2)).trans_eq (by ring))

private theorem cross_bound {p q : Point} {r s : ℝ} (hp : Box r p) (hq : Box s q) :
    |cross p q|≤2*(r*s) := by
  unfold cross
  exact (abs_sub _ _).trans ((add_le_add (prod_bound hp.1 hq.2) (prod_bound hp.2 hq.1)).trans_eq (by ring))

private theorem area_bound {a b c : Point} {r : ℝ} (ha : Box r a) (hb : Box r b) (hc : Box r c) :
    |orient a b c|≤8*r^2 := by
  exact (cross_bound (sub_box hb ha) (sub_box hc ha)).trans_eq (by ring)

private theorem area_change {a b c u v w : Point} {r : ℝ}
    (ha : Box 1 a) (hb : Box 1 b) (hc : Box 1 c)
    (hu : Box r u) (hv : Box r v) (hw : Box r w) (hr : r≤1) :
    |orient (a+u) (b+v) (c+w)-orient a b c|≤24*r := by
  have id : orient (a+u) (b+v) (c+w)-orient a b c =
      cross (v-u) (c-a) + cross (b-a) (w-u) + cross (v-u) (w-u) := by
    simp [orient,cross]
    ring
  rw [id]
  have t := (abs_add_le (cross (v-u) (c-a)+cross (b-a) (w-u)) (cross (v-u) (w-u))).trans
    (add_le_add (abs_add_le (cross (v-u) (c-a)) (cross (b-a) (w-u))) le_rfl)
  have h := (add_le_add (add_le_add (cross_bound (sub_box hv hu) (sub_box hc ha))
    (cross_bound (sub_box hb ha) (sub_box hw hu))) (cross_bound (sub_box hv hu) (sub_box hw hu)))
  have hr0 := (abs_nonneg _).trans hu.1
  exact t.trans (h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hr hr0]))

private noncomputable def errorTerm (p u a b c v w z : Point) :=
  normSq u*orient (a+v) (b+w) (c+z) + 2*dot p u*(orient (a+v) (b+w) (c+z)-orient a b c)

private theorem row_bound {p u a b c v w z : Point} {r : ℝ}
    (hp : Box 1 p) (ha : Box 1 a) (hb : Box 1 b) (hc : Box 1 c)
    (hu : Box r u) (hv : Box r v) (hw : Box r w) (hz : Box r z) (hr : r≤1) :
    |errorTerm p u a b c v w z|≤160*r^2 := by
  have h0 := (abs_nonneg _).trans hu.1
  have hnorm : |normSq u|≤2*r^2 := by simpa [normSq,dot,pow_two] using dot_bound hu hu
  have hdot : |2*dot p u| ≤ 4*r := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := dot_bound hp hu
    linarith
  have hh : ((1+r)^2:ℝ)≤4 := by
    have := mul_le_mul (by linarith : 1+r≤2) (by linarith : 1+r≤2) (by linarith : 0≤1+r) (by norm_num : (0:ℝ)≤2)
    nlinarith
  have ho : |orient (a+v) (b+w) (c+z)|≤32 :=
    (area_bound (add_box ha hv) (add_box hb hw) (add_box hc hz)).trans (by linarith)
  unfold errorTerm
  exact (abs_add_le _ _).trans ((add_le_add (prod_bound hnorm ho)
    (prod_bound hdot (area_change ha hb hc hv hw hz hr))).trans_eq (by ring))

theorem quadratic_remainder {a b c d u v w z : Point} {r : ℝ}
    (ha : normSq a=1) (hb : normSq b=1) (hc : normSq c=1) (hd : normSq d=1)
    (hu : Box r u) (hv : Box r v) (hw : Box r w) (hz : Box r z) (hr : r≤1) :
    |incircle (a+u) (b+v) (c+w) (d+z)-radial a b c d u v w z| ≤ 640*r^2 := by
  have sq (p k : Point) (h : normSq p=1) : normSq (p+k)-1=2*dot p k+normSq k := by
    rw [← h]
    simp [normSq,dot]
    ring
  have id : incircle (a+u) (b+v) (c+w) (d+z)-radial a b c d u v w z =
      errorTerm a u b c d v w z-errorTerm b v a c d u w z+
      errorTerm c w a b d u v z-errorTerm d z a b c u v w := by
    rw [shifted _ _ _ _ 1, sq _ _ ha, sq _ _ hb, sq _ _ hc, sq _ _ hd]
    unfold errorTerm radial
    ring
  have four (x y z t : ℝ) : |x-y+z-t|≤|x|+|y|+|z|+|t| := by
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le (x-y) z).trans
      (add_le_add (abs_sub x y) le_rfl)) le_rfl)
  rw [id]
  apply (four _ _ _ _).trans
  have ka := unit_box ha
  have kb := unit_box hb
  have kc := unit_box hc
  have kd := unit_box hd
  linarith only [row_bound ka kb kc kd hu hv hw hz hr, row_bound kb ka kc kd hv hu hw hz hr,
    row_bound kc ka kb kd hw hu hv hz hr, row_bound kd ka kb kc hz hu hv hw hr]

end MostLikelyDelaunay.IncircleStability
