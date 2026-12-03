-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCyclicLists
import MostLikelyDelaunay.HullLabelEvent

namespace MostLikelyDelaunay.HullCyclicTemplate

open Set IncirclePolynomial HullLabelDecoder HullCyclic HullFixedLabels
open HullGeometry HullSupport HullGaussianRegion HullJitterCoupling
open HullCyclicLists

abbrev Lab (m : ℕ) := (Anchor m ⊕ Unit) ⊕ Fin m

def lowAt (m k : ℕ) : Lab m := .inl (.inl (.inl ⟨min k m, by omega⟩))

def topR (m : ℕ) : Lab m := .inl (.inl (.inr true))

def topL (m : ℕ) : Lab m := .inl (.inl (.inr false))

def probeLab (m : ℕ) : Lab m := .inl (.inr ())

def cand {m : ℕ} (i : Fin m) : Lab m := .inr i

noncomputable def place {m : ℕ} (X : Fin m → Point) (P : Point) : Lab m → Point
  | .inl (.inl a) => pos m a
  | .inl (.inr _) => P
  | .inr i => X i

def mid (m : ℕ) (S : Finset (Fin m)) (k : ℕ) : List (Lab m) :=
  if h : k < m then (if (⟨k, h⟩ : Fin m) ∈ S then [cand ⟨k, h⟩] else []) else []

def lowerPart (m : ℕ) (S : Finset (Fin m)) : ℕ → List (Lab m)
  | 0 => []
  | k + 1 => lowerPart m S k ++ (mid m S k ++ [lowAt m (k + 1)])

def canonical (m : ℕ) (S : Finset (Fin m)) : List (Lab m) :=
  lowAt m 0 :: (lowerPart m S m ++ [topR m, topL m])

def template (m : ℕ) : List (Lab m) := canonical m Finset.univ

inductive Step {m : ℕ} (S : Finset (Fin m)) : Lab m → Lab m → Prop
  | out (i : Fin m) : i ∈ S → Step S (lowAt m i.val) (cand i)
  | back (i : Fin m) : i ∈ S → Step S (cand i) (lowAt m (i.val + 1))
  | flat (i : Fin m) : i ∉ S → Step S (lowAt m i.val) (lowAt m (i.val + 1))
  | right : Step S (lowAt m m) (topR m)
  | top : Step S (topR m) (topL m)
  | left : Step S (topL m) (lowAt m 0)

variable {m : ℕ}

def inLower (S : Finset (Fin m)) (k : ℕ) : Lab m → Prop
  | .inl (.inl (.inl j)) => j.val ≤ k
  | .inl (.inl (.inr _)) => False
  | .inl (.inr _) => False
  | .inr i => i.val < k ∧ i ∈ S

theorem mid_in {S : Finset (Fin m)} {k : ℕ} (hk : k < m) (hS : (⟨k, hk⟩ : Fin m) ∈ S) :
    mid m S k = [cand ⟨k, hk⟩] := by
  simp [mid, hk, hS]

theorem mid_out {S : Finset (Fin m)} {k : ℕ} (hk : k < m) (hS : (⟨k, hk⟩ : Fin m) ∉ S) :
    mid m S k = [] := by
  simp [mid, hk, hS]

theorem mem_mid {S : Finset (Fin m)} {k : ℕ} {x : Lab m} :
    x ∈ mid m S k ↔ ∃ i : Fin m, i.val = k ∧ i ∈ S ∧ x = cand i := by
  unfold mid
  split_ifs with h hS
  · rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨k, h⟩, rfl, hS, rfl⟩
    · rintro ⟨i, rfl, _, rfl⟩
      rfl
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨i, rfl, hi, rfl⟩
    exact hS hi
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨i, rfl, _, _⟩
    exact h i.isLt

theorem mem_lower (S : Finset (Fin m)) {k : ℕ} (hk : k ≤ m) (x : Lab m) :
    x ∈ lowAt m 0 :: lowerPart m S k ↔ inLower S k x := by
  induction k with
  | zero =>
    rw [lowerPart, List.mem_singleton]
    rcases x with ((j | b) | u) | i
    · simp only [lowAt, inLower, Sum.inl.injEq, Fin.ext_iff]
      constructor <;> intro h <;> omega
    · simp [lowAt, inLower]
    · simp [lowAt, inLower]
    · simp [lowAt, inLower]
  | succ k ih =>
    have hk' : k < m := by omega
    rw [lowerPart, ← List.cons_append, List.mem_append, ih hk'.le, List.mem_append, mem_mid,
      List.mem_singleton]
    rcases x with ((j | b) | u) | i
    · simp only [inLower, lowAt, cand, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, and_false,
        exists_false, false_or]
      constructor <;> intro h <;> omega
    · simp [inLower, lowAt, cand]
    · simp [inLower, lowAt, cand]
    · simp only [inLower, lowAt, cand, Sum.inr.injEq, reduceCtorEq, or_false]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨i', h1, h2, rfl⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge i.val k with lt | ge
        · exact Or.inl ⟨lt, h2⟩
        · exact Or.inr ⟨i, by omega, h2, rfl⟩

theorem nodup_lower (S : Finset (Fin m)) {k : ℕ} (hk : k ≤ m) :
    (lowAt m 0 :: lowerPart m S k).Nodup := by
  induction k with
  | zero => simp [lowerPart]
  | succ k ih =>
    have hk' : k < m := by omega
    rw [lowerPart, ← List.cons_append, List.nodup_append]
    refine ⟨ih hk'.le, ?_, ?_⟩
    · by_cases hS : (⟨k, hk'⟩ : Fin m) ∈ S
      · rw [mid_in hk' hS]
        simp [cand, lowAt]
      · rw [mid_out hk' hS]
        simp
    · intro x hx y hy e
      subst e
      rw [mem_lower S hk'.le] at hx
      rw [List.mem_append, mem_mid, List.mem_singleton] at hy
      rcases hy with ⟨i, hi, _, rfl⟩ | rfl
      · simp only [inLower, cand] at hx
        omega
      · simp only [lowAt, inLower] at hx
        omega

theorem mem_canonical (S : Finset (Fin m)) (x : Lab m) :
    x ∈ canonical m S ↔ (∃ a, x = .inl (.inl a)) ∨ (∃ i ∈ S, x = cand i) := by
  rw [canonical, ← List.cons_append, List.mem_append, mem_lower S le_rfl]
  rcases x with ((j | b) | u) | i
  · simp [inLower, Nat.le_of_lt_succ j.isLt]
  · cases b <;> simp [inLower, topR, topL]
  · simp [inLower, topR, topL, cand]
  · simp [inLower, topR, topL, cand]

theorem nodup_canonical (S : Finset (Fin m)) : (canonical m S).Nodup := by
  rw [canonical, ← List.cons_append, List.nodup_append]
  refine ⟨nodup_lower S le_rfl, by simp [topR, topL], ?_⟩
  intro x hx y hy e
  subst e
  rw [mem_lower S le_rfl] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> simp [inLower, topR, topL] at hx

theorem length_canonical (S : Finset (Fin m)) : 3 ≤ (canonical m S).length := by
  simp only [canonical, List.length_cons, List.length_append, List.length_nil]
  omega

theorem template_candidates (i : Fin m) : Sum.inr i ∈ template m :=
  (mem_canonical Finset.univ _).mpr (Or.inr ⟨i, Finset.mem_univ i, rfl⟩)

theorem filter_lower (S : Finset (Fin m)) (f : Lab m → Bool) (hl : ∀ a, f (.inl a) = true)
    (hr : ∀ i, f (.inr i) = decide (i ∈ S)) (k : ℕ) :
    (lowerPart m Finset.univ k).filter f = lowerPart m S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : (mid m Finset.univ k).filter f = mid m S k := by
      by_cases h : k < m
      · rw [mid_in h (Finset.mem_univ _)]
        by_cases hS : (⟨k, h⟩ : Fin m) ∈ S
        · rw [mid_in h hS]
          simp [cand, hr, hS]
        · rw [mid_out h hS]
          simp [cand, hr, hS]
      · simp [mid, h]
    rw [lowerPart, lowerPart, List.filter_append, List.filter_append, ih, hm]
    simp [lowAt, hl]

theorem filter_template (S : Finset (Fin m)) (f : Lab m → Bool) (hl : ∀ a, f (.inl a) = true)
    (hr : ∀ i, f (.inr i) = decide (i ∈ S)) : (template m).filter f = canonical m S := by
  rw [template, canonical, canonical, List.filter_cons, List.filter_append,
    filter_lower S f hl hr]
  simp [lowAt, topR, topL, hl]

theorem canonicalBoundary_eq (S : Finset (Fin m)) :
    canonicalBoundary (template m) S = boundary (canonical m S) := by
  unfold canonicalBoundary
  congr 1
  apply filter_template
  · intro a; rfl
  · intro i; rfl

theorem step_ne {S : Finset (Fin m)} {a b : Lab m} (st : Step S a b) : a ≠ b := by
  cases st with
  | out i _ => simp [lowAt, cand]
  | back i _ => simp [lowAt, cand]
  | flat i _ =>
    have := i.isLt
    simp only [lowAt, ne_eq, Sum.inl.injEq, Fin.mk.injEq]
    omega
  | right => simp [lowAt, topR]
  | top => simp [topR, topL]
  | left => simp [lowAt, topL]

private theorem last_concat {α : Type*} (l : List α) (x : α) : (l ++ [x]).getLast? = some x := by
  simp

theorem chain_lower (S : Finset (Fin m)) {k : ℕ} (hk : k ≤ m) :
    List.IsChain (Step S) (lowAt m 0 :: lowerPart m S k) ∧
      (lowAt m 0 :: lowerPart m S k).getLast? = some (lowAt m k) := by
  induction k with
  | zero => simp [lowerPart]
  | succ k ih =>
    have hk' : k < m := by omega
    obtain ⟨c, l⟩ := ih hk'.le
    rw [lowerPart, ← List.cons_append]
    refine ⟨List.isChain_append.mpr ⟨c, ?_, ?_⟩,
      by rw [← List.append_assoc]; exact last_concat _ _⟩
    · by_cases hS : (⟨k, hk'⟩ : Fin m) ∈ S
      · rw [mid_in hk' hS]
        exact List.isChain_cons_cons.mpr ⟨Step.back ⟨k, hk'⟩ hS, by simp⟩
      · rw [mid_out hk' hS]
        simp
    · rw [l]
      intro x hx y hy
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      by_cases hS : (⟨k, hk'⟩ : Fin m) ∈ S
      · rw [mid_in hk' hS] at hy
        simp only [List.singleton_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hy
        subst hy
        exact Step.out ⟨k, hk'⟩ hS
      · rw [mid_out hk' hS] at hy
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact Step.flat ⟨k, hk'⟩ hS

theorem step_edges (S : Finset (Fin m)) {a b : Lab m} (h : (a, b) ∈ edges (canonical m S)) :
    Step S a b := by
  have chain : List.IsChain (Step S) (canonical m S ++ [lowAt m 0]) := by
    obtain ⟨c, l⟩ := chain_lower S (le_refl m)
    rw [canonical, ← List.cons_append, List.append_assoc]
    refine List.isChain_append.mpr ⟨c, ?_, ?_⟩
    · exact List.isChain_cons_cons.mpr ⟨Step.top, List.isChain_cons_cons.mpr ⟨Step.left, by simp⟩⟩
    · rw [l]
      intro x hx y hy
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      exact Step.right
  exact forall_edges (xs := canonical m S) (a := lowAt m 0) rfl chain h

def relabelFun (m : ℕ) : Lab m → Label (Anchor m) (Fin m)
  | .inl (.inl a) => .inl a
  | .inl (.inr u) => .inr (.inr u)
  | .inr i => .inr (.inl i)

def relabelInv (m : ℕ) : Label (Anchor m) (Fin m) → Lab m
  | .inl a => .inl (.inl a)
  | .inr (.inl i) => .inr i
  | .inr (.inr u) => .inl (.inr u)

def relabel (m : ℕ) : Lab m ≃ Label (Anchor m) (Fin m) where
  toFun := relabelFun m
  invFun := relabelInv m
  left_inv := by rintro ((a | u) | i) <;> rfl
  right_inv := by rintro (a | i | u) <;> rfl

theorem place_eq (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point) (z : Fin m → Point)
    (y : Point) (k : Lab m) :
    place (fun i => cen i + s i • z i) (o + y) k =
      location (pos m) cen s o (z, y) (relabel m k) := by
  rcases k with ((a | u) | i) <;> rfl

theorem vertex_equiv {L L' : Type*} (e : L ≃ L') (F : L' → Point) (k : L) :
    vertex (F ∘ e) k ↔ F (e k) ∉ convexHull ℝ (range fun j : {j : L' // j ≠ e k} => F j) := by
  have same : range (fun j : {j : L // j ≠ k} => F (e j)) =
      range (fun j : {j : L' // j ≠ e k} => F j) := by
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨e j, fun h => hj (e.injective h)⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      refine ⟨⟨e.symm j, fun h => hj ?_⟩, by simp⟩
      rw [← h, Equiv.apply_symm_apply]
  simp only [vertex, Function.comp_apply, same]

theorem relabel_target (S : Finset (Fin m)) (k : Lab m) :
    relabel m k ∈ target (A := Anchor m) S ↔ k ∈ canonical m S := by
  rw [mem_canonical]
  show relabelFun m k ∈ target (A := Anchor m) S ↔ _
  rcases k with ((a | u) | i) <;> simp [relabelFun, target, cand]

def labelled (X : Fin m → Point) (P : Point) (S : Finset (Fin m)) : Prop :=
  ∀ k : Lab m, k ∈ canonical m S ↔ vertex (place X P) k

theorem mem_labelEvent (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point) (S : Finset (Fin m))
    (z : Fin m → Point) (y : Point) :
    (z, y) ∈ labelEvent (pos m) cen s o S ↔ labelled (fun i => cen i + s i • z i) (o + y) S := by
  have hp : place (fun i => cen i + s i • z i) (o + y) =
      location (pos m) cen s o (z, y) ∘ relabel m := funext (place_eq cen s o z y)
  unfold labelled
  rw [hp]
  change (∀ j, j ∈ target S ↔ location (pos m) cen s o (z, y) j ∉
    convexHull ℝ (range fun k : {k // k ≠ j} => location (pos m) cen s o (z, y) k)) ↔ _
  constructor
  · intro h k
    rw [vertex_equiv, ← relabel_target]
    exact h _
  · intro h j
    have hk := h ((relabel m).symm j)
    rw [vertex_equiv, ← relabel_target, Equiv.apply_symm_apply] at hk
    exact hk

theorem labelled_iff (hm : 0 < m) (X : Fin m → Point) (P : Point) (S : Finset (Fin m))
    (hx : ∀ i, |(X i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)) (hy : ∀ i, |(X i).2 - (middle m i).2| ≤ 1)
    (sep : ∀ k, P ≠ old X k) :
    labelled X P S ↔ (∀ i, i ∈ S ↔ height m i (X i) < 0) ∧ P ∈ convexHull ℝ (range (old X)) := by
  have h := HullLabelEvent.labels_iff hm X (fun _ => 0) P S (fun _ => 0) 0
    (by simpa using hx) (by simpa using hy) (by simpa using sep)
  rw [mem_labelEvent] at h
  simpa using h

end MostLikelyDelaunay.HullCyclicTemplate
