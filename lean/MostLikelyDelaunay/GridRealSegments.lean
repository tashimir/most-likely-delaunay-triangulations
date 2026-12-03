-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridCheckExact

namespace MostLikelyDelaunay.GridRealSegments
open GridCurves PlaneLayoutGrid

def lerp (a b : ℚ) (s : ℝ) : ℝ := a+s*((b:ℝ)-a)

def point (a b : Point) (s : ℝ) : ℝ×ℝ := (lerp a.1 b.1 s,lerp a.2 b.2 s)

private theorem weighted {a b : ℚ} {s : ℝ} (hs : 0≤s) (hu : s≤1)
    (ha : 0≤a) (hb : 0≤b) (eq : lerp a b s=0) :
    ((0:ℝ)<a → s=1) ∧ ((0:ℝ)<b → s=0) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hu) (show 0≤(a:ℝ) by exact_mod_cast ha)
  have h2 := mul_nonneg hs (show 0≤(b:ℝ) by exact_mod_cast hb)
  unfold lerp at eq
  have z1 : (1-s)*(a:ℝ)=0 := by nlinarith only [h1,h2,eq]
  have z2 : s*(b:ℝ)=0 := by nlinarith only [h1,h2,eq]
  constructor
  · intro ap; have := (mul_eq_zero.mp z1).resolve_right ap.ne'; linarith
  · intro bp; exact (mul_eq_zero.mp z2).resolve_right bp.ne'

private theorem strict {a b : ℚ} {s : ℝ} (hs : 0≤s) (hu : s≤1)
    (side : GridDrawingCheck.strictSide a b) (z : lerp a b s=0) : False := by
  rcases side with ⟨a0,b0⟩|⟨a0,b0⟩
  · obtain ⟨l,r⟩:=weighted hs hu a0.le b0.le z
    linarith [l (by exact_mod_cast a0), r (by exact_mod_cast b0)]
  · have zz : lerp (-a) (-b) s=0 := by unfold lerp at *; push_cast; linarith
    obtain ⟨l,r⟩:=weighted hs hu (neg_nonneg.mpr a0.le) (neg_nonneg.mpr b0.le) zz
    linarith [l (by exact_mod_cast neg_pos.mpr a0), r (by exact_mod_cast neg_pos.mpr b0)]

private theorem weak {a b : ℚ} {s : ℝ} (hs : 0≤s) (hu : s≤1)
    (side : GridDrawingCheck.weakSide a b) (z : lerp a b s=0) : s=0 ∨ s=1 := by
  rcases side with ⟨a0,b0,ap|bp⟩|⟨a0,b0,ap|bp⟩
  · exact .inr ((weighted hs hu a0 b0 z).1 (by exact_mod_cast ap))
  · exact .inl ((weighted hs hu a0 b0 z).2 (by exact_mod_cast bp))
  all_goals
    have zz : lerp (-a) (-b) s=0 := by unfold lerp at *; push_cast; linarith
    have pair:=weighted hs hu (neg_nonneg.mpr a0) (neg_nonneg.mpr b0) zz
  · exact .inr (pair.1 (by exact_mod_cast neg_pos.mpr ap))
  · exact .inl (pair.2 (by exact_mod_cast neg_pos.mpr bp))

private theorem below {a b c d : ℚ} {s t : ℝ} (hs : 0≤s) (hu : s≤1) (ht : 0≤t) (hv : t≤1)
    (ab : a≠b) (ord : a≤c ∧ a≤d ∧ b≤c ∧ b≤d) (eq : lerp a b s=lerp c d t) : s=0 ∨ s=1 := by
  let k := max a b
  have ac : k≤c := max_le ord.1 ord.2.2.1
  have ad : k≤d := max_le ord.2.1 ord.2.2.2
  have lower := mul_nonneg (sub_nonneg.mpr hv) (show 0≤(c:ℝ)-k by exact_mod_cast sub_nonneg.mpr ac)
  have upper := mul_nonneg ht (show 0≤(d:ℝ)-k by exact_mod_cast sub_nonneg.mpr ad)
  have ha : 0≤k-a := sub_nonneg.mpr (le_max_left ..)
  have hb : 0≤k-b := sub_nonneg.mpr (le_max_right ..)
  have la := mul_nonneg (sub_nonneg.mpr hu) (show (0:ℝ)≤(k-a:ℚ) by exact_mod_cast ha)
  have lb := mul_nonneg hs (show (0:ℝ)≤(k-b:ℚ) by exact_mod_cast hb)
  have z : lerp (k-a) (k-b) s=0 := by unfold lerp at *; push_cast at *; nlinarith only [lower,upper,la,lb,eq]
  have side : 0<k-a ∨ 0<k-b := by by_contra! h; apply ab; linarith only [ha,hb,h.1,h.2]
  exact weak hs hu (.inl ⟨ha,hb,side⟩) z

private theorem axis {a b c d : ℚ} {s t : ℝ} (hs : 0≤s) (hu : s≤1) (ht : 0≤t) (hv : t≤1)
    (h : GridDrawingCheck.axisGap a b c d) (eq : lerp a b s=lerp c d t) :
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  have neg : lerp (-a) (-b) s=lerp (-c) (-d) t := by unfold lerp at *; push_cast; linarith
  rcases h with ⟨ab,cd,⟨ac,ad,bc,bd⟩|⟨ca,cb,da,db⟩⟩
  · exact ⟨below hs hu ht hv ab ⟨ac,ad,bc,bd⟩ eq,
      below ht hv hs hu (fun h => cd (by linarith only [h])) ⟨neg_le_neg ac,neg_le_neg bc,neg_le_neg ad,neg_le_neg bd⟩ neg.symm⟩
  · exact ⟨below hs hu ht hv (fun h => ab (by linarith only [h])) ⟨neg_le_neg ca,neg_le_neg da,neg_le_neg cb,neg_le_neg db⟩ neg,
      below ht hv hs hu cd ⟨ca,cb,da,db⟩ eq.symm⟩

private theorem zero_line {a b c d : Point} {s t : ℝ} (eq : point a b s=point c d t) :
    lerp (orient a b c) (orient a b d) t=0 := by
  have ex:=congrArg Prod.fst eq
  have ey:=congrArg Prod.snd eq
  dsimp [point,lerp] at ex ey
  unfold lerp orient; push_cast
  linear_combination ((b.2:ℝ)-a.2)*ex - ((b.1:ℝ)-a.1)*ey

theorem real_edges (P : GridInput n m) (planar : meetsOnlyAtEnds P) (i j : Fin m) (ij : i≠j)
    (s t : ℝ) (hs : 0≤s) (hu : s≤1) (ht : 0≤t) (hv : t≤1)
    (eq : point (GridDrawingCheck.pt P (P.g i).1) (GridDrawingCheck.pt P (P.g i).2) s =
      point (GridDrawingCheck.pt P (P.g j).1) (GridDrawingCheck.pt P (P.g j).2) t) :
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  have accept := (GridDrawingCheck.exact_check P).2 planar
  have both := List.all_eq_true.mp (List.all_eq_true.mp accept i (List.mem_finRange i)) j (List.mem_finRange j)
  rcases (of_decide_eq_true both).resolve_left ij with h|h|⟨h,k⟩|h|h
  · exact (strict ht hv h (zero_line eq)).elim
  · exact (strict hs hu h (zero_line eq.symm)).elim
  · exact ⟨weak hs hu k (zero_line eq.symm),weak ht hv h (zero_line eq)⟩
  · exact axis hs hu ht hv h (congrArg Prod.fst eq)
  · exact axis hs hu ht hv h (congrArg Prod.snd eq)

end MostLikelyDelaunay.GridRealSegments
