-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.PlaneEmbeddingChords
import Mathlib.Data.Rat.Cast.Order

namespace MostLikelyDelaunay.PlaneEmbeddingRouter

open PlaneEmbeddingTree PlaneEmbeddingChords PlaneEmbeddingXor

def wire (a b : ℕ) (x y : ℚ) : Prop :=
  let l : ℚ := (min a b : ℕ)
  let r : ℚ := (max a b : ℕ)
  (x=l ∧ 0≤y ∧ y≤r-l) ∨ (l≤x ∧ x≤r ∧ y=r-l) ∨ (x=r ∧ 0≤y ∧ y≤r-l)

private theorem between_normal (a b z : ℕ) :
    inside a b z = decide (min a b < z ∧ z < max a b) := by
  rcases le_total a b with h|h
  · simp [inside,min_eq_left h,max_eq_right h]; omega
  · simp [inside,min_eq_right h,max_eq_left h]; omega

private theorem layout {a b c d : ℕ} (ab : a<b) (cd : c<d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (same : decide (a<c ∧ c<b) = decide (a<d ∧ d<b)) :
    b<c ∨ d<a ∨ (a<c ∧ d<b) ∨ (c<a ∧ b<d) := by
  by_cases h : a<c ∧ c<b <;> by_cases k : a<d ∧ d<b <;> simp [h,k] at same <;> omega

private theorem wire_bounds {a b : ℕ} {x y : ℚ} (w : wire a b x y) :
    ((min a b:ℕ):ℚ)≤x ∧ x≤((max a b:ℕ):ℚ) ∧ 0≤y ∧ y≤((max a b:ℕ):ℚ)-((min a b:ℕ):ℚ) := by
  have ord : ((min a b:ℕ):ℚ)≤(max a b:ℕ) := by exact_mod_cast (min_le_max : min a b≤max a b)
  unfold wire at w
  rcases w with ⟨w,h,j⟩|⟨h,j,w⟩|⟨w,h,j⟩ <;> subst_vars <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem nested {a b c d : ℕ} (left : min a b < min c d) (right : max c d < max a b)
    {x y : ℚ} (p : wire a b x y) (q : wire c d x y) : False := by
  have l : ((min a b:ℕ):ℚ)<(min c d:ℕ) := by exact_mod_cast left
  have r : ((max c d:ℕ):ℚ)<(max a b:ℕ) := by exact_mod_cast right
  obtain ⟨ql,qr,_,qh⟩ := wire_bounds q
  unfold wire at p
  rcases p with ⟨eq,_,_⟩|⟨_,_,eq⟩|⟨eq,_,_⟩ <;> push_cast at * <;> linarith

private theorem disjoint_ends {a b c d : ℕ} (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
    min a b≠min c d ∧ min a b≠max c d ∧ max a b≠min c d ∧ max a b≠max c d := by
  rcases le_total a b with h|h <;> rcases le_total c d with j|j <;> omega

theorem disjoint {a b c d : ℕ} (ab : a≠b) (cd : c≠d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (noCross : xor (inside a b c) (inside a b d)=false)
    {x y : ℚ} (p : wire a b x y) (q : wire c d x y) : False := by
  have sep := disjoint_ends ac ad bc bd
  have same : inside a b c=inside a b d := by
    revert noCross; cases inside a b c <;> cases inside a b d <;> decide
  rw [between_normal,between_normal] at same
  have rel : decide (min a b<min c d ∧ min c d<max a b) =
      decide (min a b<max c d ∧ max c d<max a b) := by
    rcases le_total c d with h|h
    · simpa [min_eq_left h,max_eq_right h] using same
    · simpa [min_eq_right h,max_eq_left h] using same.symm
  obtain h|h|h|h := layout (a:=min a b) (b:=max a b) (c:=min c d) (d:=max c d)
    (by omega) (by omega) sep.1 sep.2.1 sep.2.2.1 sep.2.2.2 rel
  · obtain ⟨_,r,_,_⟩ := wire_bounds p
    obtain ⟨l,_,_,_⟩ := wire_bounds q
    exact (not_lt_of_ge (l.trans r)) (by exact_mod_cast h)
  · obtain ⟨l,_,_,_⟩ := wire_bounds p
    obtain ⟨_,r,_,_⟩ := wire_bounds q
    exact (not_lt_of_ge (l.trans r)) (by exact_mod_cast h)
  · exact nested h.1 h.2 p q
  · exact nested h.1 h.2 q p

theorem routed (t : PlaneEmbeddingTree.Tree n) (x : Row n) (e f : Chord t)
    (ee : e.1≠e.2) (ff : f.1≠f.2) (sep : separate e f) (nocross : alternates t x e f=false)
    (u v : ℚ) : ¬(wire (position x t e.1) (position x t e.2) u v ∧
      wire (position x t f.1) (position x t f.2) u v) := by
  let inj:=position_injective x t
  rintro ⟨p,q⟩
  exact disjoint (inj.ne ee) (inj.ne ff) (inj.ne sep.1) (inj.ne sep.2.2.1)
    (inj.ne sep.2.1) (inj.ne sep.2.2.2) nocross p q

end MostLikelyDelaunay.PlaneEmbeddingRouter
