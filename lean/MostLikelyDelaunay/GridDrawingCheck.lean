-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutFromGrid

namespace MostLikelyDelaunay.GridDrawingCheck

open GridCurves PlaneLayoutGrid

abbrev strictSide (a b : ℚ) := (0<a ∧ 0<b) ∨ (a<0 ∧ b<0)
abbrev weakSide (a b : ℚ) := (0≤a ∧ 0≤b ∧ (0<a ∨ 0<b)) ∨ (a≤0 ∧ b≤0 ∧ (a<0 ∨ b<0))
abbrev axisGap (a b c d : ℚ) := a≠b ∧ c≠d ∧
  ((a≤c ∧ a≤d ∧ b≤c ∧ b≤d) ∨ (c≤a ∧ c≤b ∧ d≤a ∧ d≤b))

def interp (a b : Point) (s : ℚ) : Point := (mix a.1 b.1 s,mix a.2 b.2 s)

abbrev Good (a b c d : Point) :=
  strictSide (orient a b c) (orient a b d) ∨ strictSide (orient c d a) (orient c d b) ∨
  (weakSide (orient a b c) (orient a b d) ∧ weakSide (orient c d a) (orient c d b)) ∨
  axisGap a.1 b.1 c.1 d.1 ∨ axisGap a.2 b.2 c.2 d.2

private theorem positive {a b s : ℚ} (hs : 0≤s) (hs' : s≤1) (ha : 0<a) (hb : 0<b) :
    0 < mix a b s := by
  unfold mix
  have h := mul_nonneg (sub_nonneg.mpr hs') ha.le
  rcases eq_or_lt_of_le hs with rfl|pos
  · simpa using ha
  · nlinarith only [h,mul_pos pos hb]

private theorem interior {a b s : ℚ} (hs : 0<s) (hs' : s<1)
    (ha : 0≤a) (hb : 0≤b) (one : 0<a ∨ 0<b) : 0<mix a b s := by
  unfold mix
  rcases one with hp|hp
  · nlinarith only [mul_pos (sub_pos.mpr hs') hp,mul_nonneg hs.le hb]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs'.le) ha,mul_pos hs hp]

private theorem no_root {a b s : ℚ} (hs : 0≤s) (hs' : s≤1) (h : strictSide a b) :
    mix a b s ≠ 0 := by
  rcases h with h|h
  · exact (positive hs hs' h.1 h.2).ne'
  · have p := positive hs hs' (neg_pos.mpr h.1) (neg_pos.mpr h.2)
    unfold mix at *; linarith

private theorem end_root {a b s : ℚ} (hs : 0≤s) (hs' : s≤1) (h : weakSide a b)
    (z : mix a b s=0) : s=0 ∨ s=1 := by
  by_contra! bad
  have p := lt_of_le_of_ne hs (Ne.symm bad.1)
  have q := lt_of_le_of_ne hs' bad.2
  rcases h with ⟨a0,b0,os⟩|⟨a0,b0,os⟩
  · exact (interior p q a0 b0 os).ne' z
  · have pos := interior p q (neg_nonneg.mpr a0) (neg_nonneg.mpr b0) (os.imp neg_pos.mpr neg_pos.mpr)
    unfold mix at *; linarith

private theorem upper_impossible {a b c d s t : ℚ} (hs : 0<s) (hs' : s<1)
    (ht : 0≤t) (ht' : t≤1) (ab : a≠b) (ac : a≤c) (ad : a≤d) (bc : b≤c) (bd : b≤d) :
    mix a b s < mix c d t := by
  have hh (z : ℚ) (az : a≤z) (bz : b≤z) : mix a b s<z := by
    have diff : 0<z-a ∨ 0<z-b := by by_contra! bad; apply ab; linarith only [bad.1,bad.2,az,bz]
    have pos := interior hs hs' (sub_nonneg.mpr az) (sub_nonneg.mpr bz) diff
    unfold mix at *; linarith only [pos]
  have h1 := hh c ac bc; have h2 := hh d ad bd
  have pos := positive ht ht' (sub_pos.mpr h1) (sub_pos.mpr h2)
  unfold mix at *; linarith only [pos]

private theorem ordered_ends {a b c d s t : ℚ} (hs : 0≤s) (hs' : s≤1)
    (ht : 0≤t) (ht' : t≤1) (ab : a≠b) (cd : c≠d)
    (ord : a≤c ∧ a≤d ∧ b≤c ∧ b≤d) (eq : mix a b s=mix c d t) :
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  obtain ⟨ac,ad,bc,bd⟩ := ord
  constructor
  · by_contra! bad
    exact (upper_impossible (lt_of_le_of_ne hs bad.1.symm) (lt_of_le_of_ne hs' bad.2)
      ht ht' ab ac ad bc bd).ne eq
  · by_contra! bad
    have lt := upper_impossible (lt_of_le_of_ne ht bad.1.symm) (lt_of_le_of_ne ht' bad.2)
      hs hs' (show -c ≠ -d by intro h; apply cd; linarith only [h]) (neg_le_neg ac) (neg_le_neg bc) (neg_le_neg ad) (neg_le_neg bd)
    unfold mix at *; linarith

private theorem axis_ends {a b c d s t : ℚ} (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1)
    (ok : axisGap a b c d) (same : mix a b s = mix c d t) : (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  obtain ⟨ab,cd,h|h⟩ := ok
  · exact ordered_ends hs hs' ht ht' ab cd h same
  · exact (ordered_ends ht ht' hs hs' cd ab h same.symm).symm

private theorem affine (a b c d : Point) (s : ℚ) :
    orient a b (interp c d s)=mix (orient a b c) (orient a b d) s := by
  unfold orient interp mix
  dsimp only; ring

private theorem on_line (a b : Point) (s : ℚ) : orient a b (interp a b s)=0 := by
  unfold orient interp mix; dsimp only; ring

theorem separated {a b c d : Point} (ok : Good a b c d) {s t : ℚ}
    (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1) (same : interp a b s=interp c d t) :
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  have z : mix (orient a b c) (orient a b d) t=0 := by rw [←affine,←same,on_line]
  have w : mix (orient c d a) (orient c d b) s=0 := by rw [←affine,same,on_line]
  rcases ok with ok|ok|⟨ct,as'⟩|ok|ok
  · exact ((no_root ht ht' ok) z).elim
  · exact ((no_root hs hs' ok) w).elim
  · exact ⟨end_root hs hs' as' w,end_root ht ht' ct z⟩
  · exact axis_ends hs hs' ht ht' ok (congrArg Prod.fst same)
  · exact axis_ends hs hs' ht ht' ok (congrArg Prod.snd same)

def pt {n m} (P : GridInput n m) (v : Fin n) : Point := (P.x v,P.y v)

def check {n m} (P : GridInput n m) : Bool :=
  (List.finRange m).all fun e => (List.finRange m).all fun f =>
    decide (e=f ∨ Good (pt P (P.g e).1) (pt P (P.g e).2) (pt P (P.g f).1) (pt P (P.g f).2))

theorem certifies {n m} (P : GridInput n m) (ok : check P=true) : meetsOnlyAtEnds P := by
  intro e f ne s t hs hs' ht ht' hx hy
  have both := List.all_eq_true.mp (List.all_eq_true.mp ok e (List.mem_finRange e)) f (List.mem_finRange f)
  have good := (of_decide_eq_true both).resolve_left ne
  exact separated good hs hs' ht ht' (Prod.ext hx hy)

end MostLikelyDelaunay.GridDrawingCheck
