-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.FullPattern

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.HistogramBound

variable {T : Type*} [Fintype T] [DecidableEq T]

def count {n : ℕ} (x : Fin n → T) (t : T) : ℕ :=
  ∑ i, if x i=t then 1 else 0

def beats {n : ℕ} (x : Fin n → T) (w t : T) := count x w≤count x t

instance {n : ℕ} (x : Fin n → T) (w t : T) : Decidable (beats x w t) :=
  inferInstanceAs (Decidable (count x w≤count x t))

noncomputable def tilt (a : ℝ) (w t x : T) : ℝ :=
  a^(if x=t then 1 else 0 : ℕ) / a^(if x=w then 1 else 0 : ℕ)

omit [Fintype T] in
theorem tilt_product {a : ℝ} (ha : 1≤a) {n : ℕ} (x : Fin n → T) (w t : T)
    (h : beats x w t) : 1≤∏ i, tilt a w t (x i) := by
  have pos : 0<a := by linarith
  simp only [tilt,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
  exact (one_le_div (pow_pos pos _)).2 (pow_le_pow_right₀ ha h)

theorem tilt_mean (p : T → ℝ) (total : ∑ x, p x=1) (w t : T) (ne : t≠w)
    {a : ℝ} :
    (∑ x, p x*tilt a w t x)=1+p t*(a-1)+p w*(1/a-1) := by
  have per (x : T) : p x*tilt a w t x=p x+(if x=t then p t*(a-1) else 0)+
      (if x=w then p w*(1/a-1) else 0) := by
    by_cases xt : x=t
    · subst x; simp [tilt,ne]; ring
    · by_cases xw : x=w
      · subst x; simp [tilt,xt]; ring
      · simp [tilt,xt,xw]
  simp only [per,Finset.sum_add_distrib]
  simp [total]

theorem competitor {n : ℕ} (p : T → ℝ) (pos : ∀ t, 0≤p t)
    (total : ∑ t, p t=1) (w t : T) (ne : t≠w) {g : ℝ}
    (hg : 0<g) (gap : p t≤(1-g)*p w) :
    (∑ x : Fin n → T, if beats x w t then ∏ i, p (x i) else 0) ≤
      Real.exp (-(n:ℝ)*(p w*g^2/4)) := by
  let a : ℝ := 1+g/2
  have ha : 1≤a := by dsimp [a]; linarith
  have apos : 0<a := by linarith
  have tiltpos (y : T) : 0≤tilt a w t y := by unfold tilt; positivity
  have hz (y : T) : 0≤p y*tilt a w t y := mul_nonneg (pos y) (tiltpos y)
  have hop : 1-g/2≤1/a := by
    apply (le_div_iff₀ apos).2
    dsimp [a]; nlinarith [sq_nonneg g]
  have scale : (∑ y, p y*tilt a w t y) ≤ 1-p w*g^2/4 := by
    rw [tilt_mean p total w t ne (a:=a)]
    have inverse : 1/a-1= -(g/2)*(1/a) := by field_simp; dsimp [a]; ring
    rw [inverse]
    have pay := mul_le_mul_of_nonneg_left hop (mul_nonneg (pos w) (show 0≤g/2 by linarith))
    have revenue := mul_le_mul_of_nonneg_right gap (show 0≤g/2 by linarith)
    dsimp [a] at *; nlinarith only [pay,revenue]
  calc
    _ ≤ ∑ x : Fin n → T, ∏ i, (p (x i)*tilt a w t (x i)) := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with h
      · rw [Finset.prod_mul_distrib]
        exact le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => pos _) (tilt_product ha x w t h)
      · exact Finset.prod_nonneg fun i _ => hz _
    _ = (∑ y, p y*tilt a w t y)^n := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (y : T) => p y*tilt a w t y)]
      simp
    _ ≤ Real.exp (-(n:ℝ)*(p w*g^2/4)) := by
      rw [show -(n:ℝ)*(p w*g^2/4)=(n:ℝ)*(-(p w*g^2/4)) by ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => hz y) (scale.trans (Real.one_sub_le_exp_neg _)) _

end MostLikelyDelaunay.HistogramBound
