-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCyclicTemplate
import MostLikelyDelaunay.HullPolygon

namespace MostLikelyDelaunay.HullCyclicGeometry

open Set IncirclePolynomial HullLabelDecoder HullCyclic HullFixedLabels
open HullGeometry HullSupport HullGaussianRegion HullJitterCoupling
open HullCyclicLists HullCyclicTemplate

variable {m : ℕ}

theorem place_low (X : Fin m → Point) (P : Point) {k : ℕ} (hk : k ≤ m) :
    place X P (lowAt m k) = lower m k := by
  simp [place, lowAt, pos, Nat.min_eq_left hk]

theorem place_topR (X : Fin m → Point) (P : Point) : place X P (topR m) = upperRight m := rfl

theorem place_topL (X : Fin m → Point) (P : Point) : place X P (topL m) = upperLeft m := rfl

theorem place_cand (X : Fin m → Point) (P : Point) (i : Fin m) : place X P (cand i) = X i := rfl

theorem all_sites {X : Fin m → Point} {P : Point} (probe : P ∈ convexHull ℝ (range (old X)))
    {a b : Point} (anchors : ∀ v : Anchor m, 0 ≤ orient a b (pos m v))
    (cands : ∀ i, 0 ≤ orient a b (X i)) (c : Lab m) : 0 ≤ orient a b (place X P c) := by
  have sub : range (old X) ⊆ {z | 0 ≤ orient a b z} := by
    rintro _ ⟨v | i, rfl⟩
    exacts [anchors v, cands i]
  rcases c with ((v | u) | i)
  · exact anchors v
  · exact convexHull_min sub (convex_left a b) probe
  · exact cands i

theorem core_left {a b : Point} (anchors : ∀ v : Anchor m, 0 ≤ orient a b (pos m v))
    {z : Point} (hz : z ∈ core m) : 0 ≤ orient a b z := by
  rw [← core_range] at hz
  exact convexHull_min (by rintro _ ⟨v, rfl⟩; exact anchors v) (convex_left a b) hz

private theorem anchors_of {a b : Point} (low : ∀ j : ℕ, j ≤ m → 0 ≤ orient a b (lower m j))
    (ul : 0 ≤ orient a b (upperLeft m)) (ur : 0 ≤ orient a b (upperRight m)) (v : Anchor m) :
    0 ≤ orient a b (pos m v) := by
  rcases v with j | (_ | _)
  · exact low j (Nat.le_of_lt_succ j.isLt)
  · exact ul
  · exact ur

private theorem small_x {X : Fin m → Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (i : Fin m) :
    |(X i).1 - (middle m i).1| ≤ 1 :=
  (hx i).trans ((div_le_one (by positivity)).2 (by linarith [show (0:ℝ) ≤ m by positivity]))

private theorem flat_left {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) (i : Fin m) (hi : 0 ≤ height m i (X i))
    (c : Lab m) : 0 ≤ orient (lower m i) (lower m (i.val+1)) (place X P c) := by
  apply all_sites probe
  · intro v
    rw [oriented]
    have hv : pos m v ∈ core m := by
      rw [← core_range]
      exact subset_convexHull ℝ _ ⟨v, rfl⟩
    linarith [core_inside m i i.isLt hv]
  · intro j
    rw [oriented]
    by_cases e : j = i
    · subst e
      linarith
    · linarith [separated i.isLt X hx hy j (fun h => e (Fin.ext h))]

private theorem right_left {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) (c : Lab m) :
    0 ≤ orient (lower m m) (upperRight m) (place X P c) := by
  have key (z : Point) : orient (lower m m) (upperRight m) z = 20*(m:ℝ)^2 * (20*m - z.1) := by
    simp only [orient, lower, upperRight]; ring
  apply all_sites probe
  · apply anchors_of
    · intro j hj
      rw [key]
      refine mul_nonneg (by positivity) ?_
      have : (j:ℝ) ≤ m := by exact_mod_cast hj
      simp only [lower]
      linarith
    · rw [key]
      refine mul_nonneg (by positivity) ?_
      simp only [upperLeft, sub_zero]
      positivity
    · rw [key]
      simp [upperRight]
  · intro i
    rw [key]
    refine mul_nonneg (by positivity) ?_
    obtain ⟨_, h2, _⟩ := HullPolygon.horizontal_bounds i.isLt (X i) (hx i) (hy i)
    have : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    linarith

private theorem top_left {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) (c : Lab m) :
    0 ≤ orient (upperRight m) (upperLeft m) (place X P c) := by
  have key (z : Point) : orient (upperRight m) (upperLeft m) z = 20*(m:ℝ) * (20*m^2 - z.2) := by
    simp only [orient, upperLeft, upperRight]; ring
  apply all_sites probe
  · apply anchors_of
    · intro j hj
      rw [key]
      refine mul_nonneg (by positivity) ?_
      have : (j:ℝ) ≤ m := by exact_mod_cast hj
      simp only [lower]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ j by positivity) (show (0:ℝ) ≤ m - j by linarith),
        sq_nonneg (m:ℝ)]
    · rw [key]; simp [upperLeft]
    · rw [key]; simp [upperRight]
  · intro i
    rw [key]
    refine mul_nonneg (by positivity) ?_
    obtain ⟨_, _, h3⟩ := HullPolygon.horizontal_bounds i.isLt (X i) (hx i) (hy i)
    linarith

private theorem left_left {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) (c : Lab m) :
    0 ≤ orient (upperLeft m) (lower m 0) (place X P c) := by
  have key (z : Point) : orient (upperLeft m) (lower m 0) z = 20*(m:ℝ)^2 * z.1 := by
    simp only [orient, lower, upperLeft, Nat.cast_zero]; ring
  apply all_sites probe
  · apply anchors_of
    · intro j _
      rw [key]
      simp only [lower]
      positivity
    · rw [key]; simp [upperLeft]
    · rw [key]; simp only [upperRight]; positivity
  · intro i
    rw [key]
    refine mul_nonneg (by positivity) ?_
    obtain ⟨h1, _, _⟩ := HullPolygon.horizontal_bounds i.isLt (X i) (hx i) (hy i)
    linarith [show (0:ℝ) ≤ 20*(i.val:ℝ) by positivity]

noncomputable def extend (X : Fin m → Point) (k : ℕ) : Point :=
  if h : k < m then X ⟨k, h⟩ else 0

theorem extend_fin (X : Fin m → Point) (i : Fin m) : extend X i = X i := by simp [extend]

theorem orient_side (a b z : Point) (h : a.1 ≠ b.1) :
    orient a b z = (b.1 - a.1) * HullChain.side a b z := by
  have hb : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have e : (b.2 - a.2) / (b.1 - a.1) * (b.1 - a.1) = b.2 - a.2 := div_mul_cancel₀ _ hb
  unfold orient HullChain.side HullChain.line HullChain.slope
  linear_combination (z.1 - a.1) * e

theorem clipped_out {i : ℕ} {p : Point} (hp : height m i p < 0) :
    HullRoof.clipped m i p = p := by
  simp [HullRoof.clipped, max_eq_left hp.le]

private theorem chain_left {X : Fin m → Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    {e : ℕ} (he : e < 2*m) {k : ℕ} (hk : k ≤ 2*m) :
    0 ≤ orient (HullRoof.chain m (extend X) e) (HullRoof.chain m (extend X) (e+1))
      (HullRoof.chain m (extend X) k) := by
  have ex : ∀ k, k < m → |(extend X k).1 - (middle m k).1| ≤ 1/(m+1:ℝ) := fun k hk => by
    simpa [extend, hk] using hx ⟨k, hk⟩
  have ey : ∀ k, k < m → |(extend X k).2 - (middle m k).2| ≤ 1 := fun k hk => by
    simpa [extend, hk] using hy ⟨k, hk⟩
  obtain ⟨xs, inc⟩ := HullRoof.monotone (extend X) ex ey
  rw [orient_side _ _ _ (xs e he).ne]
  exact mul_nonneg (sub_nonneg.mpr (xs e he).le) (HullChain.supporting _ _ xs inc he hk)

private theorem cap_sites {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) {e : ℕ} (he : e < 2*m)
    (ul : 0 ≤ orient (HullRoof.chain m (extend X) e)
      (HullRoof.chain m (extend X) (e+1)) (upperLeft m))
    (ur : 0 ≤ orient (HullRoof.chain m (extend X) e)
      (HullRoof.chain m (extend X) (e+1)) (upperRight m)) (c : Lab m) :
    0 ≤ orient (HullRoof.chain m (extend X) e) (HullRoof.chain m (extend X) (e+1))
      (place X P c) := by
  have anchors := anchors_of (fun j hj => by
    have h := chain_left hx hy he (k := 2*j) (by omega)
    rwa [HullRoof.even] at h) ul ur
  apply all_sites probe anchors
  intro j
  have hj' := j.isLt
  by_cases hj : height m j (X j) < 0
  · have h := chain_left hx hy he (k := 2*j.val+1) (by omega)
    rwa [HullRoof.odd, extend_fin, clipped_out hj] at h
  · exact core_left anchors (HullInside.near_inward j.isLt (X j) (small_x hx j) (hy j)
      (not_lt.mp hj))

private theorem out_left {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) (i : Fin m) (hi : height m i (X i) < 0)
    (c : Lab m) : 0 ≤ orient (lower m i) (X i) (place X P c) := by
  have he : 2 * i.val < 2 * m := by have := i.isLt; omega
  have c0 : HullRoof.chain m (extend X) (2*i.val) = lower m i :=
    HullRoof.even _ _ _
  have c1 : HullRoof.chain m (extend X) (2*i.val+1) = X i := by
    rw [HullRoof.odd, extend_fin, clipped_out hi]
  have dx : 0 < (X i).1 - (lower m i).1 := by
    linarith [(HullRoof.near_x m i (X i) (small_x hx i)).1]
  obtain ⟨h1, h2, _, _⟩ := HullRoof.slope_bounds i.isLt (X i) (hx i) (hy i)
  rw [clipped_out hi] at h1 h2
  simp only [HullSupport.slope] at h1 h2
  have hi0 : (0:ℝ) ≤ i.val := by positivity
  have him : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have top (z : Point) : orient (lower m i) (X i) z = ((X i).1 - (lower m i).1) *
      (z.2 - ((lower m i).2 + HullChain.slope (lower m i) (X i) * (z.1 - (lower m i).1))) :=
    orient_side _ _ _ (sub_pos.mp dx).ne
  set σ := HullChain.slope (lower m i) (X i)
  have ul : 0 ≤ orient (lower m i) (X i) (upperLeft m) := by
    rw [top]
    refine mul_nonneg dx.le ?_
    simp only [upperLeft, lower]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 20*(i.val:ℝ) by positivity),
      sq_nonneg (m:ℝ), sq_nonneg (i.val:ℝ)]
  have ur : 0 ≤ orient (lower m i) (X i) (upperRight m) := by
    rw [top]
    refine mul_nonneg dx.le ?_
    simp only [upperRight, lower]
    nlinarith [mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 20*m - 20*(i.val:ℝ) by linarith),
      sq_nonneg ((m:ℝ) - i.val),
      mul_nonneg (show (0:ℝ) ≤ m by positivity) (show (0:ℝ) ≤ m - 1 by linarith)]
  rw [← c0, ← c1] at ul ur ⊢
  exact cap_sites hx hy probe he ul ur c

private theorem back_left {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) (i : Fin m) (hi : height m i (X i) < 0)
    (c : Lab m) : 0 ≤ orient (X i) (lower m (i.val+1)) (place X P c) := by
  have he : 2 * i.val + 1 < 2 * m := by have := i.isLt; omega
  have c1 : HullRoof.chain m (extend X) (2*i.val+1) = X i := by
    rw [HullRoof.odd, extend_fin, clipped_out hi]
  have c2 : HullRoof.chain m (extend X) (2*i.val+1+1) = lower m (i.val+1) := by
    rw [show 2*i.val+1+1 = 2*(i.val+1) by ring, HullRoof.even]
  have dx : 0 < (lower m (i.val+1)).1 - (X i).1 := by
    linarith [(HullRoof.near_x m i (X i) (small_x hx i)).2]
  obtain ⟨_, _, h3, h4⟩ := HullRoof.slope_bounds i.isLt (X i) (hx i) (hy i)
  rw [clipped_out hi] at h3 h4
  simp only [HullSupport.slope] at h3 h4
  have hi0 : (0:ℝ) ≤ i.val := by positivity
  have him : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have line := HullChain.second (X i) (lower m (i.val+1)) (sub_pos.mp dx)
  have top (z : Point) : orient (X i) (lower m (i.val+1)) z = ((lower m (i.val+1)).1 - (X i).1) *
      (z.2 - ((X i).2 + HullChain.slope (X i) (lower m (i.val+1)) * (z.1 - (X i).1))) :=
    orient_side _ _ _ (sub_pos.mp dx).ne
  simp only [HullChain.side, HullChain.line] at line
  set τ := HullChain.slope (X i) (lower m (i.val+1))
  have ul : 0 ≤ orient (X i) (lower m (i.val+1)) (upperLeft m) := by
    rw [top]
    refine mul_nonneg dx.le ?_
    simp only [upperLeft, lower] at line ⊢
    push_cast at line ⊢
    nlinarith [mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 20*((i.val:ℝ)+1) by positivity),
      sq_nonneg (m:ℝ), sq_nonneg (i.val:ℝ)]
  have ur : 0 ≤ orient (X i) (lower m (i.val+1)) (upperRight m) := by
    rw [top]
    refine mul_nonneg dx.le ?_
    simp only [upperRight, lower] at line ⊢
    push_cast at line ⊢
    nlinarith [mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ 20*m - 20*((i.val:ℝ)+1) by linarith),
      sq_nonneg ((m:ℝ) - i.val - 1), sq_nonneg (m:ℝ)]
  rw [← c1, ← c2] at ul ur ⊢
  exact cap_sites hx hy probe he ul ur c

theorem weak {X : Fin m → Point} {P : Point} {S : Finset (Fin m)}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (cross : ∀ i, i ∈ S ↔ height m i (X i) < 0) (probe : P ∈ convexHull ℝ (range (old X)))
    {a b : Lab m} (st : Step S a b) (c : Lab m) :
    0 ≤ orient (place X P a) (place X P b) (place X P c) := by
  cases st with
  | out i hi =>
    rw [place_low X P i.isLt.le, place_cand]
    exact out_left hx hy probe i ((cross i).mp hi) c
  | back i hi =>
    rw [place_low X P (k := i.val + 1) (by have := i.isLt; omega), place_cand]
    exact back_left hx hy probe i ((cross i).mp hi) c
  | flat i hi =>
    rw [place_low X P i.isLt.le, place_low X P (k := i.val + 1) (by have := i.isLt; omega)]
    exact flat_left hx hy probe i (not_lt.mp fun h => hi ((cross i).mpr h)) c
  | right =>
    rw [place_low X P le_rfl, place_topR]
    exact right_left hx hy probe c
  | top =>
    rw [place_topR, place_topL]
    exact top_left hx hy probe c
  | left =>
    rw [place_topL, place_low X P (Nat.zero_le m)]
    exact left_left hx hy probe c

theorem supported_canonical {X : Fin m → Point} {P : Point} {S : Finset (Fin m)}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (cross : ∀ i, i ∈ S ↔ height m i (X i) < 0) (probe : P ∈ convexHull ℝ (range (old X)))
    (general : ∀ a b c : Lab m, a ≠ b → a ≠ c → b ≠ c →
      orient (place X P a) (place X P b) (place X P c) ≠ 0) :
    supported (place X P) (canonical m S) := by
  refine ⟨length_canonical S, nodup_canonical S, fun a b h => ?_⟩
  have st := step_edges S h
  have ab := step_ne st
  exact ⟨ab, fun c ca cb => lt_of_le_of_ne (weak hx hy cross probe st c)
    (general a b c ab (Ne.symm ca) (Ne.symm cb)).symm⟩

theorem labelled_of_realizes {X : Fin m → Point} {P : Point} {S : Finset (Fin m)}
    (h : realizes (place X P) (canonicalBoundary (template m) S)) : labelled X P S := by
  obtain ⟨xs, hb, hs⟩ := h
  rw [canonicalBoundary_eq] at hb
  intro k
  rw [← boundary_mem hb k, mem_iff_vertex hs k]

theorem sep_of_general {X : Fin m → Point} {P : Point}
    (general : ∀ a b c : Lab m, a ≠ b → a ≠ c → b ≠ c →
      orient (place X P a) (place X P b) (place X P c) ≠ 0)
    (k : Anchor m ⊕ Fin m) : P ≠ old X k := by
  intro e
  obtain ⟨k', hk, h1⟩ : ∃ k' : Lab m, place X P k' = old X k ∧ probeLab m ≠ k' := by
    rcases k with a | i
    · exact ⟨.inl (.inl a), rfl, by simp [probeLab]⟩
    · exact ⟨.inr i, rfl, by simp [probeLab]⟩
  have zero (c : Lab m) : orient (place X P (probeLab m)) (place X P k') (place X P c) = 0 := by
    rw [hk]
    change orient P (old X k) _ = 0
    rw [← e]
    unfold orient
    ring
  by_cases t : k' = topR m
  · exact general (probeLab m) k' (topL m) h1 (by simp [probeLab, topL])
      (by rw [t]; simp [topR, topL]) (zero _)
  · exact general (probeLab m) k' (topR m) h1 (by simp [probeLab, topR]) t (zero _)

theorem realizes_iff_labelled (hm : 0 < m) {X : Fin m → Point} {P : Point} {S : Finset (Fin m)}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (general : ∀ a b c : Lab m, a ≠ b → a ≠ c → b ≠ c →
      orient (place X P a) (place X P b) (place X P c) ≠ 0) :
    realizes (place X P) (canonicalBoundary (template m) S) ↔ labelled X P S := by
  refine ⟨labelled_of_realizes, fun lab => ?_⟩
  obtain ⟨cross, probe⟩ := (labelled_iff hm X P S hx hy (sep_of_general general)).mp lab
  exact ⟨canonical m S, (canonicalBoundary_eq S).symm,
    supported_canonical hx hy cross probe general⟩

theorem realizes_iff_labelEvent (hm : 0 < m) (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point)
    (S : Finset (Fin m)) (z : Fin m → Point) (y : Point)
    (hx : ∀ i, |(cen i + s i • z i).1 - (middle m i).1| ≤ 1/(m+1:ℝ))
    (hy : ∀ i, |(cen i + s i • z i).2 - (middle m i).2| ≤ 1)
    (general : ∀ a b c : Lab m, a ≠ b → a ≠ c → b ≠ c →
      orient (place (fun i => cen i + s i • z i) (o + y) a)
        (place (fun i => cen i + s i • z i) (o + y) b)
        (place (fun i => cen i + s i • z i) (o + y) c) ≠ 0) :
    realizes (place (fun i => cen i + s i • z i) (o + y)) (canonicalBoundary (template m) S) ↔
      (z, y) ∈ labelEvent (pos m) cen s o S := by
  rw [mem_labelEvent]
  exact realizes_iff_labelled hm hx hy general

theorem eq_canonical {X : Fin m → Point} {P : Point} {S : Finset (Fin m)}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (cross : ∀ i, i ∈ S ↔ height m i (X i) < 0) (probe : P ∈ convexHull ℝ (range (old X)))
    (lab : labelled X P S) {h : Boundary (Anchor m ⊕ Unit) (Fin m)}
    (r : realizes (place X P) h) : h = canonicalBoundary (template m) S := by
  obtain ⟨xs, rfl, hs⟩ := r
  rw [canonicalBoundary_eq]
  have mem : ∀ a, a ∈ xs ↔ a ∈ canonical m S := fun a =>
    (mem_iff_vertex hs a).trans (lab a).symm
  have step : ∀ a c, (a, c) ∈ edges (canonical m S) → (a, c) ∈ edges xs := by
    intro a c hc
    have st := step_edges S hc
    obtain ⟨b, hb⟩ := exists_succ ((mem a).mpr (left_mem hc))
    have cb : c = b := succ_unique hs hb (weak hx hy cross probe st) (step_ne st).symm
    exact cb ▸ hb
  obtain ⟨k, hk⟩ := rotation_of_edges hs.2.1 (nodup_canonical S) mem step
  rw [hk]
  exact Quot.sound (Or.inr ⟨k, rfl⟩)

theorem anchor_mem (hm : 0 < m) {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X))) (sep : ∀ k, P ≠ old X k)
    {xs : List (Lab m)} (hs : supported (place X P) xs) (a : Anchor m) :
    (Sum.inl (Sum.inl a) : Lab m) ∈ xs := by
  let S := Finset.univ.filter fun i : Fin m => height m i (X i) < 0
  have lab : labelled X P S :=
    (labelled_iff hm X P S hx hy sep).mpr ⟨fun i => by simp [S], probe⟩
  exact (mem_iff_vertex hs _).mpr ((lab _).mp ((mem_canonical S _).mpr (Or.inl ⟨a, rfl⟩)))

theorem realizes_iff_eq (hm : 0 < m) {X : Fin m → Point} {P : Point}
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (probe : P ∈ convexHull ℝ (range (old X)))
    (general : ∀ a b c : Lab m, a ≠ b → a ≠ c → b ≠ c →
      orient (place X P a) (place X P b) (place X P c) ≠ 0)
    (h : Boundary (Anchor m ⊕ Unit) (Fin m)) :
    realizes (place X P) h ↔
      h = canonicalBoundary (template m) (Finset.univ.filter fun i => height m i (X i) < 0) := by
  have cross : ∀ i, i ∈ Finset.univ.filter (fun i : Fin m => height m i (X i) < 0) ↔
      height m i (X i) < 0 := fun i => by simp
  constructor
  · intro r
    exact eq_canonical hx hy cross probe
      ((labelled_iff hm X P _ hx hy (sep_of_general general)).mpr ⟨cross, probe⟩) r
  · rintro rfl
    exact ⟨canonical m _, (canonicalBoundary_eq _).symm,
      supported_canonical hx hy cross probe general⟩

end MostLikelyDelaunay.HullCyclicGeometry
