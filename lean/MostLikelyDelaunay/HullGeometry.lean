-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.IncirclePolynomial
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic

namespace MostLikelyDelaunay.HullGeometry

open IncirclePolynomial

noncomputable def lower (m j : ℕ) : Point := (20*j, 20*j*((j:ℝ)-m))

noncomputable def upperLeft (m : ℕ) : Point := (0, 20*(m:ℝ)^2)

noncomputable def upperRight (m : ℕ) : Point := (20*m, 20*(m:ℝ)^2)

noncomputable def core (m : ℕ) : Set Point := convexHull ℝ
  ({p | ∃ j : ℕ, j ≤ m ∧ p = lower m j} ∪ {upperLeft m, upperRight m})

theorem lower_edge_orientation (m i j : ℕ) :
    orient (lower m i) (lower m (i+1)) (lower m j) =
      400*((j:ℝ)-i)*((j:ℝ)-i-1) := by
  simp [orient,lower]; ring

theorem lower_edge_strict (m i j : ℕ) (hi : j ≠ i) (hn : j ≠ i+1) :
    0 < orient (lower m i) (lower m (i+1)) (lower m j) := by
  rw [lower_edge_orientation]
  rcases lt_or_gt_of_ne hi with h | h
  · have neg : (j:ℝ) - i < 0 := sub_neg.mpr (by exact_mod_cast h)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have gap : (i:ℝ)+1 < j := by exact_mod_cast (show i+1 < j by omega)
    positivity [show (0:ℝ)<j-i by linarith, show (0:ℝ)<j-i-1 by linarith]

private theorem vertex_mem (m j : ℕ) (hj : j≤m) : lower m j ∈ core m :=
  subset_convexHull ℝ _ (Or.inl ⟨j,hj,rfl⟩)

theorem rectangle_mem {m : ℕ} (hm : 0<m) {x y : ℝ}
    (hx : 0≤x) (hx' : x≤20*m) (hy : 0≤y) (hy' : y≤20*(m:ℝ)^2) :
    (x,y) ∈ core m := by
  have left : (0,0) ∈ core m := by simpa [lower] using vertex_mem m 0 (Nat.zero_le m)
  have right : (20*(m:ℝ),0) ∈ core m := by simpa [lower] using vertex_mem m m le_rfl
  have tl : upperLeft m ∈ core m := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
  have tr : upperRight m ∈ core m := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
  have cv : Convex ℝ (core m) := convex_convexHull ..
  have width : (0:ℝ)<20*m := by positivity
  have height : (0:ℝ)<20*(m:ℝ)^2 := by positivity
  let t := x/(20*m)
  let s := y/(20*(m:ℝ)^2)
  have t0 : 0≤t := div_nonneg hx width.le
  have t1 : t≤1 := (div_le_one width).2 hx'
  have s0 : 0≤s := div_nonneg hy height.le
  have s1 : s≤1 := (div_le_one height).2 hy'
  have tx : t*(20*m)=x := div_mul_cancel₀ _ width.ne'
  have sy : s*(20*(m:ℝ)^2)=y := div_mul_cancel₀ _ height.ne'
  have blend (P Q : Point) (hp : P∈core m) (hq : Q∈core m) (u : ℝ)
      (u0 : 0≤u) (u1 : u≤1) : (1-u) • P + u • Q ∈ core m :=
    cv hp hq (sub_nonneg.mpr u1) u0 (by ring)
  have bottom : (x,0) ∈ core m := by
    convert blend _ _ left right t t0 t1 using 1
    apply Prod.ext <;> simp [smul_eq_mul,tx]
  have top : (x,20*(m:ℝ)^2) ∈ core m := by
    convert blend _ _ tl tr t t0 t1 using 1
    apply Prod.ext <;> simp [upperLeft,upperRight,smul_eq_mul,tx]; ring
  convert blend _ _ bottom top s s0 s1 using 1
  apply Prod.ext <;> simp [smul_eq_mul,sy]; ring

theorem probe_disk_subset {m : ℕ} (hm : 0<m) {x y : ℝ}
    (disk : (x-10*m)^2+(y-10*(m:ℝ)^2)^2 ≤ (10*(m:ℝ))^2) :
    (x,y) ∈ core m := by
  have h1 : (1:ℝ)≤m := by exact_mod_cast hm
  have m2 : (m:ℝ)≤(m:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℝ)≤m by positivity)]
  have xb := abs_le.mp (abs_le_of_sq_le_sq (show (x-10*(m:ℝ))^2 ≤ _ by nlinarith only [disk,sq_nonneg (y-10*(m:ℝ)^2)]) (show (0:ℝ)≤10*m by positivity))
  have yb := abs_le.mp (abs_le_of_sq_le_sq (show (y-10*(m:ℝ)^2)^2 ≤ _ by nlinarith only [disk,sq_nonneg (x-10*(m:ℝ))]) (show (0:ℝ)≤10*m by positivity))
  exact rectangle_mem hm (by linarith) (by linarith) (by linarith) (by linarith)

noncomputable def cap (a b M z : Point) (s : ℝ) : Set Point :=
  convexHull ℝ ({a,b,M+s • z} : Set Point)

theorem cap_nested (a b M z : Point) (hM : M ∈ convexHull ℝ ({a,b} : Set Point))
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) : cap a b M z s ⊆ cap a b M z t := by
  by_cases ht : t = 0
  · have e : s=t := by linarith
    rw [e]
  have pos : 0<t := lt_of_le_of_ne (hs.trans hst) (Ne.symm ht)
  have memM : M ∈ cap a b M z t := by
    exact convexHull_mono (show ({a,b} : Set Point) ⊆ {a,b,M+t • z} by
      intro p hp; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp ⊢; tauto) hM
  have apex : M+t • z ∈ cap a b M z t := subset_convexHull ℝ _ (by simp)
  have u0 : 0≤s/t := div_nonneg hs pos.le
  have u1 : s/t≤1 := (div_le_one pos).2 hst
  have cv : Convex ℝ (cap a b M z t) := convex_convexHull ..
  have h := cv memM apex (sub_nonneg.mpr u1) u0 (by ring : 1-s/t+s/t=1)
  have blend : (1-s/t) • M + (s/t) • (M+t • z) = M+s • z := by
    rw [smul_add,smul_smul,div_mul_cancel₀ _ ht,← add_assoc,← add_smul]
    simp
  rw [blend] at h
  refine convexHull_min ?_ cv
  intro p hp
  rcases hp with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact h

end MostLikelyDelaunay.HullGeometry
