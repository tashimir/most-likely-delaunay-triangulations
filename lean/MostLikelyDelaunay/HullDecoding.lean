-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullScore

open scoped BigOperators

namespace MostLikelyDelaunay.HullDecoding

open HullScore

def weight {I : Type*} (a : I → ℕ) (S : Finset I) := ∑ i∈S,a i

private theorem spacing (l : ℝ) (hl : 0<l) {u v : ℕ} (different : u≠v) :
    l^2≤(l*u-l*v)^2 := by
  rcases lt_or_gt_of_ne different with h | h
  · have order : (u:ℝ)+1≤v := by exact_mod_cast (Nat.succ_le_of_lt h)
    have d := mul_le_mul_of_nonneg_left order hl.le
    nlinarith only [mul_self_le_mul_self hl.le (show l≤l*v-l*u by linarith only [d])]
  · have order : (v:ℝ)+1≤u := by exact_mod_cast (Nat.succ_le_of_lt h)
    have d := mul_le_mul_of_nonneg_left order hl.le
    nlinarith only [mul_self_le_mul_self hl.le (show l≤l*u-l*v by linarith only [d])]

theorem discrete_gap {B ℓ Q : ℝ} (lo : 7/8≤B) (hi : B≤1) (hℓ : 0<ℓ)
    {T u : ℕ} (yt : ℓ*T≤1/8) (xt : ℓ*u≤1/8) (ne : u≠T) (hQ : 0≤Q) :
    Q*ℓ^2/8≤ Q*score B (B+ℓ*T)⁻¹ (ℓ*T) - Q*score B (B+ℓ*T)⁻¹ (ℓ*u) := by
  have loss := peak_gap lo hi (by positivity) yt (by positivity) xt
  have gap := spacing ℓ hℓ ne
  have low : ℓ^2/8≤score B (B+ℓ*T)⁻¹ (ℓ*T)-score B (B+ℓ*T)⁻¹ (ℓ*u) := by linarith
  linarith only [mul_le_mul_of_nonneg_left low hQ]

theorem every_mode {I H : Type*} [Fintype I] (a : I → ℕ) (T : ℕ)
    (tag : Finset I → H) (prob : H → ℝ) (B ℓ Q : ℝ)
    (lo : 7/8≤B) (hi : B≤1) (hℓ : 0<ℓ) (small : ℓ≤1)
    (target : ℓ*T≤1/8) (sizes : ∀ S, ℓ*weight a S≤1/8)
    (baseline : 1/(2:ℝ)^Fintype.card I≤Q)
    (precision : ∀ S, |prob (tag S)-Q*score B (B+ℓ*T)⁻¹ (ℓ*weight a S)| ≤
      (1/(2:ℝ)^Fintype.card I)*ℓ^2/32)
    (outside : ∀ h, (∀ S, tag S≠h) → prob h ≤ (1/(2:ℝ)^Fintype.card I)/16)
    (yes : ∃ S, weight a S=T) (h : H) (best : ∀ z, prob z≤prob h) :
    ∃ S, tag S=h ∧ weight a S=T := by
  classical
  let b := 1/(2:ℝ)^Fintype.card I
  have hb : 0<b := by unfold b; positivity
  have hQ : 0≤Q := hb.le.trans baseline
  obtain ⟨s,hs⟩ := yes
  have exact_at := (abs_le.mp (precision s)).1
  rw [hs] at exact_at
  have maxh := best (tag s)
  have ideal0 := peak_gap lo hi (show 0≤ℓ*T by positivity) target (x:=0) (by norm_num) (by norm_num)
  have at0 : score B (B+ℓ*T)⁻¹ 0=B := by simp [score]
  rw [at0] at ideal0
  have ideal : B≤score B (B+ℓ*T)⁻¹ (ℓ*T) := by nlinarith only [ideal0,sq_nonneg (0-ℓ*T)]
  have base_mass := mul_le_mul (show b≤Q from baseline) lo (by norm_num : (0:ℝ)≤7/8) hQ
  have lower := mul_le_mul_of_nonneg_left ideal hQ
  have small2 : ℓ^2≤1 := by nlinarith only [mul_self_le_mul_self hℓ.le small]
  have err := mul_le_mul_of_nonneg_left small2 hb.le
  change -(b*ℓ^2/32)≤_ at exact_at
  by_cases canonical : ∃ Z, tag Z=h
  · obtain ⟨z,rfl⟩ := canonical
    refine ⟨z,rfl,?_⟩
    by_contra ne
    have competing := (abs_le.mp (precision z)).2
    have gap := discrete_gap lo hi hℓ target (sizes z) ne hQ
    have scale := mul_le_mul_of_nonneg_right (show b≤Q from baseline) (sq_nonneg ℓ)
    change _≤b*ℓ^2/32 at competing
    nlinarith only [competing,gap,exact_at,maxh,scale,mul_pos hb (sq_pos_of_pos hℓ)]
  · push Not at canonical
    have other := outside h canonical
    change prob h≤b/16 at other
    exfalso
    nlinarith only [exact_at,maxh,other,base_mass,lower,err,hb]

end MostLikelyDelaunay.HullDecoding
