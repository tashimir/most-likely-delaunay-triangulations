-- Supports "The most probable convex hull" in the paper.
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MostLikelyDelaunay.InsertionBox

abbrev Point := ℚ × ℚ

def coord (a δ : ℚ) (k i : ℕ) : ℚ := a + δ * (i+1) / (k+1)

def axis (a δ : ℚ) (k : ℕ) := (Finset.range k).image (coord a δ k)

def square (p : Point) (δ : ℚ) (k : ℕ) :=
  (axis p.1 δ k) ×ˢ (axis p.2 δ k)

def inside (p x : Point) (δ : ℚ) : Prop := |x.1-p.1| < δ ∧ |x.2-p.2| < δ

theorem axis_card (a : ℚ) {δ : ℚ} (hδ : 0<δ) (k : ℕ) : (axis a δ k).card = k := by
  have hk : (0:ℚ) < k+1 := by positivity
  have inj : Function.Injective (coord a δ k) := by
    intro i j h
    unfold coord at h
    have e := add_left_cancel h
    have m := (div_left_inj' hk.ne').mp e
    have s := (mul_right_inj' hδ.ne').mp m
    exact_mod_cast add_right_cancel s
  rw [axis,Finset.card_image_of_injective _ inj,Finset.card_range]

theorem coord_internal (a : ℚ) {δ : ℚ} (hd : 0<δ) {i k : ℕ} (hi : i<k) :
    |coord a δ k i-a| < δ := by
  have hk : (0:ℚ) < k+1 := by positivity
  have h : (i:ℚ)+1 < k+1 := by exact_mod_cast Nat.add_lt_add_right hi 1
  rw [coord,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hk).2 (mul_lt_mul_of_pos_left h hd)

theorem square_spec (p : Point) {δ : ℚ} (hd : 0<δ) (k : ℕ) :
    (square p δ k).card = k*k ∧ ∀ x ∈ square p δ k, inside p x δ := by
  constructor
  · rw [square,Finset.card_product,axis_card _ hd,axis_card _ hd]
  · rintro ⟨x,y⟩ hx
    obtain ⟨a,ha⟩ := Finset.mem_product.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨coord_internal _ hd (Finset.mem_range.mp hi),coord_internal _ hd (Finset.mem_range.mp hj)⟩

theorem coord_fraction (a d : ℤ) (b e k i : ℕ) (hb : 0<b) (he : 0<e) :
    coord ((a:ℚ)/b) ((d:ℚ)/e) k i =
      ( ((a:ℚ)*e*(k+1) + d*b*(i+1)) / ((b:ℚ)*e*(k+1)) ) := by
  unfold coord
  field_simp

def candidates (p : Point) (δ : ℚ) (k : ℕ) : List Point :=
  (List.range k).flatMap fun i =>
    (List.range k).map fun j => (coord p.1 δ k i, coord p.2 δ k j)

theorem mem_candidates (p x : Point) (δ : ℚ) (k : ℕ) :
    x ∈ candidates p δ k ↔ x ∈ square p δ k := by
  rcases x with ⟨x,y⟩
  simp only [candidates,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,
    square,Finset.mem_product,axis,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨i,hi,j,hj,hx,hy⟩
    exact ⟨⟨i,hi,hx⟩,j,hj,hy⟩
  · rintro ⟨⟨i,hi,hx⟩,j,hj,hy⟩
    exact ⟨i,hi,j,hj,hx,hy⟩

theorem candidate_count (p : Point) (δ : ℚ) (k : ℕ) :
    (candidates p δ k).length = k*k := by
  simp [candidates,List.length_flatMap]

end MostLikelyDelaunay.InsertionBox
