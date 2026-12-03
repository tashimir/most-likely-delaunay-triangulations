-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullGeometry

namespace MostLikelyDelaunay.HullSupport
open IncirclePolynomial HullGeometry

noncomputable def slope (m i : ℕ) : ℝ := 2*i+1-m
noncomputable def height (m i : ℕ) (p : Point) : ℝ :=
  p.2-slope m i*p.1+20*i*(i+1:ℝ)
noncomputable def middle (m i : ℕ) : Point :=
  (1/2:ℝ) • lower m i+(1/2:ℝ) • lower m (i+1)

theorem oriented (m i : ℕ) (p : Point) :
    orient (lower m i) (lower m (i+1)) p=20*height m i p := by
  simp [orient,lower,slope,height]; ring

theorem blend (m i : ℕ) (p q : Point) {t u : ℝ} (h:t+u=1) :
    height m i (t • p+u • q)=t*height m i p+u*height m i q := by
  simp only [height,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -20*i*(i+1:ℝ)*h

theorem lower_value (m i j : ℕ) :
    height m i (lower m j)=20*((j:ℝ)-i)*(j-i-1) := by
  simp [height,lower,slope]; ring

theorem all_lower (m i j : ℕ) : 0≤height m i (lower m j) := by
  rw [lower_value]
  rcases le_or_gt j i with h | h
  · have small : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have large : (i:ℝ)+1≤j := by exact_mod_cast h
    have : 0≤(j:ℝ)-i-1 := by linarith
    positivity [show 0≤(j:ℝ)-i by linarith]

theorem far_lower (m i j : ℕ) (a:j≠i) (b:j≠i+1) :
    40≤height m i (lower m j) := by
  rw [lower_value]
  rcases Nat.lt_or_gt_of_ne a with lt | gt
  · have e : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast lt
    nlinarith only [mul_nonneg (show 0≤(i:ℝ)-j-1 by linarith) (show 0≤(i:ℝ)-j+2 by linarith)]
  · have e : (i:ℝ)+2≤j := by exact_mod_cast (show i+2≤j by omega)
    nlinarith only [mul_nonneg (show 0≤(j:ℝ)-i-2 by linarith) (show 0≤(j:ℝ)-i+1 by linarith)]

theorem far_middle (m i j : ℕ) (ne:j≠i) : 20≤height m i (middle m j) := by
  rw [middle,blend m i _ _ (by norm_num)]
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · linarith [far_lower m i j ne (by omega), all_lower m i (j+1)]
  · linarith [far_lower m i (j+1) (by omega) (by omega), all_lower m i j]

theorem top (m i : ℕ) (active:i<m) :
    0<height m i (upperLeft m) ∧ 0<height m i (upperRight m) := by
  have positive : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have large : (i:ℝ)+1≤m := by exact_mod_cast active
  have h : 0≤((m:ℝ)-i)*((m:ℝ)-i-1) := mul_nonneg (by linarith) (by linarith)
  simp only [height,upperLeft,upperRight,slope]
  constructor
  · simp only [mul_zero, sub_zero]; positivity
  · nlinarith only [h,sq_pos_of_pos positive]

theorem halfplane (m i : ℕ) : Convex ℝ {p | 0≤height m i p} := by
  intro p hp q hq t u ht hu one
  change 0≤height m i (t • p+u • q)
  rw [blend _ _ _ _ one]
  exact add_nonneg (mul_nonneg ht hp) (mul_nonneg hu hq)

theorem core_inside (m i : ℕ) (hi:i<m) {p : Point} (hp:p∈core m) : 0≤height m i p := by
  apply convexHull_min (s:={z | ∃ j : ℕ,j≤m ∧ z=lower m j} ∪ {upperLeft m,upperRight m})
    (t:={z | 0≤height m i z}) _ (halfplane m i) hp
  rintro z (⟨j,_,rfl⟩|rfl|rfl)
  exacts [all_lower m i j,(top m i hi).1.le,(top m i hi).2.le]

theorem stable {m i : ℕ} (active:i<m) {p q : Point}
    (hx:|q.1-p.1|≤1/(m+1:ℝ)) (hy:|q.2-p.2|≤1) :
    |height m i q-height m i p|≤2 := by
  have h : |slope m i|≤(m:ℝ)+1 := by
    rw [abs_le]; unfold slope
    have e : (i:ℝ)≤m := by exact_mod_cast active.le
    constructor <;> linarith [show 0≤(i:ℝ) by positivity]
  have pos : 0<(m:ℝ)+1 := by positivity
  have prod := mul_le_mul h hx (abs_nonneg _) pos.le
  rw [show ((m:ℝ)+1)*(1/(m+1:ℝ))=1 by field_simp] at prod
  have e : height m i q-height m i p=(q.2-p.2)-slope m i*(q.1-p.1) := by unfold height; ring
  rw [e]; calc
    _ ≤ |q.2-p.2|+|slope m i*(q.1-p.1)| := abs_sub _ _
    _ ≤ 2 := by rw [abs_mul];linarith

theorem separated {m i : ℕ} (active:i<m) (X : Fin m→Point)
    (hx:∀j,|(X j).1-(middle m j).1|≤1/(m+1:ℝ))
    (hy:∀j,|(X j).2-(middle m j).2|≤1) (j : Fin m) (ne:j.val≠i) :
    0<height m i (X j) := by
  have e:=abs_le.mp (stable active (hx j) (hy j))
  linarith [far_middle m i j ne,e.1]

theorem outward_extreme {m : ℕ} (X : Fin m→Point)
    (hx:∀j,|(X j).1-(middle m j).1|≤1/(m+1:ℝ))
    (hy:∀j,|(X j).2-(middle m j).2|≤1) (i : Fin m) (out:height m i (X i)<0) :
    X i ∉ convexHull ℝ (core m ∪ Set.range (fun j : {j : Fin m // j≠i}=>X j)) := by
  intro inside
  have sub : core m ∪ Set.range (fun j : {j : Fin m // j≠i}=>X j) ⊆ {z | 0≤height m i z} := by
    rintro z (hz|⟨j,rfl⟩)
    · exact core_inside m i i.isLt hz
    · exact (separated i.isLt X hx hy j.val (fun h=>j.property (Fin.ext h))).le
  exact (not_lt_of_ge (convexHull_min sub (halfplane m i) inside)) out

end MostLikelyDelaunay.HullSupport
