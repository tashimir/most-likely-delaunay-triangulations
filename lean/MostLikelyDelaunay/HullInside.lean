-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullSupport

namespace MostLikelyDelaunay.HullInside
open IncirclePolynomial HullGeometry HullSupport

private theorem vertex (m j : ℕ) (hj : j≤m) : lower m j ∈ core m :=
  subset_convexHull ℝ _ (Or.inl ⟨j,hj,rfl⟩)

theorem vertical {m i : ℕ} (hi : i<m) (p : Point)
    (left : 20*(i:ℝ)≤p.1) (right : p.1≤20*((i:ℝ)+1))
    (above : 0≤height m i p) (below : p.2≤20*(m:ℝ)^2) : p∈core m := by
  let t:ℝ:=(p.1-20*i)/20
  have ht : 0≤t := by dsimp [t];linarith
  have lt : t≤1 := by dsimp [t];linarith
  let a:=lower m i
  let b:=lower m (i+1)
  let w:Point:=(1-t) • a+t • b
  have member : w∈core m := (convex_convexHull ℝ _) (vertex m _ hi.le) (vertex m _ hi)
    (sub_nonneg.mpr lt) ht (by ring)
  have wx : w.1=p.1 := by simp [w,a,b,t,lower,smul_eq_mul];ring
  have edge : height m i w=0 := by
    unfold w; rw [blend m i _ _ (by ring)];simp [a,b,lower_value]
  have wy : w.2≤p.2 := by
    unfold height at edge above; rw [wx] at edge;linarith
  let top:Point:=(p.1,20*(m:ℝ)^2)
  have topIn : top ∈ core m := rectangle_mem (by omega) (by linarith [show 0≤(i:ℝ) by positivity])
    (by
      have h : (i:ℝ)+1≤m := by exact_mod_cast hi
      linarith) (by positivity) le_rfl
  by_cases h : w.2=20*(m:ℝ)^2
  · have same : w=p := Prod.ext wx (by linarith)
    exact same ▸ member
  · have d : 0<20*(m:ℝ)^2-w.2 := by linarith [lt_of_le_of_ne (wy.trans below) h]
    let s:ℝ := (p.2-w.2)/(20*(m:ℝ)^2-w.2)
    have hs : 0≤s := div_nonneg (sub_nonneg.mpr wy) d.le
    have ls : s≤1 := (div_le_one d).2 (by linarith)
    have sy : s*(20*(m:ℝ)^2-w.2)=p.2-w.2 := div_mul_cancel₀ _ d.ne'
    have mix : (1-s) • w+s • top=p := by
      apply Prod.ext
      · simp [top,wx,smul_eq_mul];ring
      · change (1-s)*w.2+s*(20*(m:ℝ)^2)=p.2
        linarith only [sy]
    exact mix ▸ (convex_convexHull ℝ _) member topIn (sub_nonneg.mpr ls) hs (by ring)

theorem near_inward {m i : ℕ} (hi:i<m) (x : Point)
    (hx:|x.1-(middle m i).1|≤1) (hy:|x.2-(middle m i).2|≤1)
    (hin:0≤height m i x) : x∈core m := by
  have ex : (middle m i).1=20*(i:ℝ)+10 := by simp [middle,lower,smul_eq_mul];ring
  have e : (i:ℝ)+1≤m := by exact_mod_cast hi
  have non : 0≤(i:ℝ) := by positivity
  have pos : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  have y0 : (lower m i).2≤0 := by
    change 20*(i:ℝ)*((i:ℝ)-m)≤0
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have y1 : (lower m (i+1)).2≤0 := by
    simp only [lower,Nat.cast_add,Nat.cast_one]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have ym : (middle m i).2≤0 := by
    simp only [middle,Prod.snd_add,Prod.smul_snd,smul_eq_mul];linarith
  obtain ⟨xl,xr⟩:=abs_le.mp hx
  rw [ex] at xl xr
  exact vertical hi x (by linarith) (by linarith) hin
    (by nlinarith [sq_nonneg ((m:ℝ)-1),(abs_le.mp hy).2])

theorem candidate_iff {m : ℕ} (X : Fin m→Point)
    (hx:∀j,|(X j).1-(middle m j).1|≤1/(m+1:ℝ))
    (hy:∀j,|(X j).2-(middle m j).2|≤1) (i : Fin m) :
    X i ∉ convexHull ℝ (core m ∪ Set.range (fun j : {j : Fin m // j≠i}=>X j)) ↔
    height m i (X i)<0 := by
  refine ⟨?_,outward_extreme X hx hy i⟩
  intro out
  by_contra! hin
  have inK:=near_inward i.isLt (X i) ((hx i).trans ((div_le_one (by positivity)).2 (by linarith [show (0:ℝ)≤m by positivity]))) (hy i) hin
  exact out (subset_convexHull ℝ _ (Or.inl inK))

end MostLikelyDelaunay.HullInside
