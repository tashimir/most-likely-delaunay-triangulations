-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MostLikelyDelaunay.LatticePacking

abbrev Point := ℝ × ℝ
abbrev Grid := ℤ × ℤ

noncomputable def centre (a : Grid) : Point := (2*(a.1:ℝ), 2*(a.2:ℝ))

noncomputable def sqdist (x y : Point) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

def reaches (x : Point) (a : Grid) : Prop := sqdist x (centre a) ≤ (11/10:ℝ)^2

theorem pair_distance {x : Point} {a b : Grid} (ha : reaches x a) (hb : reaches x b) :
    sqdist (centre a) (centre b) ≤ (22/10:ℝ)^2 := by
  change sqdist x (centre a) ≤ _ at ha
  change sqdist x (centre b) ≤ _ at hb
  unfold sqdist at *
  nlinarith only [ha, hb, sq_nonneg (2*x.1-(centre a).1-(centre b).1),
    sq_nonneg (2*x.2-(centre a).2-(centre b).2)]

private theorem unit_step {x : Point} {a b : Grid} (ha : reaches x a) (hb : reaches x b) :
    (a.1-b.1)^2 + (a.2-b.2)^2 ≤ 1 := by
  have h := pair_distance ha hb
  have hreal : ((a.1:ℝ)-b.1)^2 + ((a.2:ℝ)-b.2)^2 < 2 := by
    dsimp [sqdist,centre] at h
    linarith only [h]
  have hi : (a.1-b.1)^2 + (a.2-b.2)^2 < 2 := by exact_mod_cast hreal
  omega

private def colour (a : Grid) : Bool := decide ((a.1+a.2)%2 = 0)

private theorem colour_injective {x : Point} {a b : Grid} (ha : reaches x a) (hb : reaches x b)
    (same : colour a = colour b) : a = b := by
  have h := unit_step ha hb
  have eqmod : (a.1+a.2)%2 = (b.1+b.2)%2 := by
    by_cases hr : (a.1+a.2)%2 = 0 <;> by_cases hs : (b.1+b.2)%2 = 0 <;>
      simp_all [colour]
    omega
  have small {u v : ℤ} (hs : u^2+v^2 ≤ 1) : -1 ≤ u ∧ u ≤ 1 := by
    constructor
    · by_contra! hlt
      have h2 : u ≤ -2 := by omega
      nlinarith only [hs,sq_nonneg v, mul_nonneg_of_nonpos_of_nonpos (by omega : u+2 ≤ 0)
        (by omega : u-2 ≤ 0)]
    · by_contra! hlt
      have h2 : 2 ≤ u := by omega
      nlinarith only [hs,sq_nonneg v, mul_nonneg (by omega : 0 ≤ u-2) (by omega : 0 ≤ u+2)]
  have dx := small h
  have dy := small (u := a.2-b.2) (v := a.1-b.1) (by linarith only [h])
  have hx : a.1-b.1 = -1 ∨ a.1-b.1 = 0 ∨ a.1-b.1 = 1 := by omega
  have hy : a.2-b.2 = -1 ∨ a.2-b.2 = 0 ∨ a.2-b.2 = 1 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rw [hx,hy] at h <;> norm_num at h <;> exact Prod.ext (by omega) (by omega)

theorem at_most_two {C : Type*} (loc : C → Grid) (inj : Function.Injective loc)
    (x : Point) (S : Finset C) (inside : ∀ q ∈ S, reaches x (loc q)) : S.card ≤ 2 := by
  classical
  have h : Set.InjOn (fun q => colour (loc q)) S := by
    intro i hi j hj same
    exact inj (colour_injective (inside i hi) (inside j hj) same)
  rw [← Finset.card_image_of_injOn h]
  exact (Finset.card_le_univ _).trans_eq (by decide)

end MostLikelyDelaunay.LatticePacking
