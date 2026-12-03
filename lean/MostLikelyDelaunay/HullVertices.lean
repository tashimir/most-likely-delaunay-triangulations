-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullSupport

namespace MostLikelyDelaunay.HullVertices
open IncirclePolynomial HullGeometry HullSupport

noncomputable def tangent (m j : ℕ) (p : Point) : ℝ :=
  p.2-(2*j-(m:ℝ))*p.1+20*(j:ℝ)^2

theorem value (m i j : ℕ) :
    tangent m j (lower m i)=20*((i:ℝ)-j)^2 := by
  simp [tangent,lower]; ring

theorem strict (m i j : ℕ) (ne:i≠j) :
    20≤tangent m j (lower m i) := by
  rw [value]
  rcases lt_or_gt_of_ne ne with lt|gt
  · have e : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast lt
    nlinarith only [sq_nonneg ((j:ℝ)-i-1),e]
  · have e : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast gt
    nlinarith only [sq_nonneg ((i:ℝ)-j-1),e]

theorem affine (m j : ℕ) (p q : Point) {t u : ℝ} (h:t+u=1) :
    tangent m j (t • p+u • q)=t*tangent m j p+u*tangent m j q := by
  simp only [tangent,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -20*(j:ℝ)^2*h

theorem middle_gap (m i j : ℕ) : 10≤tangent m j (middle m i) := by
  rw [middle,affine m j _ _ (by norm_num)]
  by_cases e:i=j
  · subst i; rw [value,value]; push_cast; linarith
  · linarith [strict m i j e,show 0≤tangent m j (lower m (i+1)) by rw [value];positivity]

theorem perturbed {m j : ℕ} (hj:j≤m) {p q : Point}
    (hx:|q.1-p.1|≤1/(m+1:ℝ)) (hy:|q.2-p.2|≤1) :
    |tangent m j q-tangent m j p|≤2 := by
  have e : (j:ℝ)≤m := by exact_mod_cast hj
  have h : |2*(j:ℝ)-m|≤(m:ℝ)+1 := by
    rw [abs_le];constructor <;> linarith [show 0≤(j:ℝ) by positivity]
  have pos : 0<(m:ℝ)+1 := by positivity
  have prod:=mul_le_mul h hx (abs_nonneg _) pos.le
  rw [show ((m:ℝ)+1)*(1/(m+1:ℝ))=1 by field_simp] at prod
  have id : tangent m j q-tangent m j p=(q.2-p.2)-(2*j-(m:ℝ))*(q.1-p.1) := by unfold tangent;ring
  rw [id]
  calc _ ≤ |q.2-p.2|+|(2*j-(m:ℝ))*(q.1-p.1)| := abs_sub _ _
       _ ≤ 2 := by rw [abs_mul];linarith

private theorem open_halfplane (m j : ℕ) : Convex ℝ {z | 0<tangent m j z} := by
  intro p hp q hq t u ht hu one
  change 0<tangent m j p at hp
  change 0<tangent m j q at hq
  change 0<tangent m j (t • p+u • q)
  rw [affine _ _ _ _ one]
  by_cases hz:t=0
  · rw [hz,show u=1 by linarith,zero_mul,one_mul,zero_add];exact hq
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) hp) (mul_nonneg hu hq.le)

theorem lower_extreme {m : ℕ} (hm:0<m) (j : Fin (m+1)) (X : Fin m→Point)
    (hx:∀i,|(X i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀i,|(X i).2-(middle m i).2|≤1) :
    lower m j ∉ convexHull ℝ
      (({z | ∃ i : ℕ, i≤m ∧ i≠j.val ∧ z=lower m i} ∪ {upperLeft m,upperRight m}) ∪ Set.range X) := by
  intro inside
  have hj:j.val≤m := Nat.le_of_lt_succ j.isLt
  have pos : 0<(m:ℝ) := by exact_mod_cast hm
  have sub : (({z | ∃ i : ℕ, i≤m ∧ i≠j.val ∧ z=lower m i} ∪ {upperLeft m,upperRight m}) ∪ Set.range X)
       ⊆ {z | 0<tangent m j z} := by
    rintro z ((⟨i,_,ne,rfl⟩|rfl|rfl)|⟨i,rfl⟩)
    · change 0<tangent m j (lower m i)
      linarith [strict m i j ne]
    · change 0<tangent m j (upperLeft m)
      simp only [tangent,upperLeft,mul_zero,sub_zero];positivity
    · change 0<20*(m:ℝ)^2-(2*(j.val:ℝ)-m)*(20*m)+20*j.val^2
      nlinarith only [sq_pos_of_pos pos,sq_nonneg ((m:ℝ)-j.val)]
    · change 0<tangent m j (X i)
      linarith [(abs_le.mp (perturbed hj (hx i) (hy i))).1,middle_gap m i j]
  have wrong:=convexHull_min sub (open_halfplane m j) inside
  change 0<tangent m j (lower m j) at wrong
  simp [value] at wrong

end MostLikelyDelaunay.HullVertices
