-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.PhaseAffine

open scoped BigOperators
open MeasureTheory

namespace MostLikelyDelaunay.BlockFactors

theorem exp_error {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) : Real.exp x - 1 ≤ 2*x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h' := mul_le_mul_of_nonneg_right hs (Real.exp_pos x).le
  have cap : Real.exp x ≤ 2 := by linarith only [h,h']
  nlinarith only [h, mul_le_mul_of_nonneg_left cap hx]

theorem subset_bounds {V : Type*} [Fintype V] (S : Finset V) (f n : V → ℝ)
    {m A E : ℝ} (hn : ∀ i, 0 ≤ n i) (hm : (∑ i, n i) ≤ m) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (henv : ∀ i, |f i-1| ≤ E*n i*A) (hsmall : E*m*A ≤ 1/16) :
    7/8 ≤ ∏ i ∈ S, f i ∧ (∏ i ∈ S, f i) ≤ 9/8 := by
  have sumE : ∑ i ∈ S, E*n i*A ≤ E*m*A := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)).trans hm) hE) hA
  have small := exp_error (Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg hE (hn i)) hA))
    (sumE.trans (by linarith))
  have close := PhaseProduct.product_near_one S f (fun i => E*n i*A) (fun i _ => henv i)
  constructor <;> linarith only [(abs_le.mp close).1, (abs_le.mp close).2, small, sumE, hsmall]

theorem cell_envelope {n A D G C lam : ℝ} (hn : 1 ≤ n) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hsize : 12*D*n*A ≤ 1/4) (hfield : |lam| ≤ A) :
    n*(2*C*A)+(12*D*n*A)^2*Real.exp (12*D*n*A)+3*G*|lam| ≤ (2*C+18*D+3*G)*n*A := by
  let x := 12*D*n*A
  have hn' : 0 ≤ n := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs : x ≤ 1/4 := hsize
  have exp1 := exp_error hx (by linarith)
  have sq : x^2 ≤ x := by nlinarith [mul_nonneg hx (show 0 ≤ 1-x by linarith)]
  have term := mul_le_mul sq (show Real.exp x ≤ 3/2 by linarith) (Real.exp_pos _).le hx
  have fld := mul_le_mul_of_nonneg_left hfield (show 0 ≤ 3*G by positivity)
  have nA := mul_le_mul_of_nonneg_right hn hA
  have fld' := mul_le_mul_of_nonneg_left nA (show 0 ≤ 3*G by positivity)
  dsimp [x] at term
  linarith only [term,fld,fld']

theorem affine_budget {V : Type*} [Fintype V] [DecidableEq V] (P : V → Bool → ℝ) (n : V → ℝ)
    (S : Finset V) {m A w E F L B M lam : ℝ}
    (hn : ∀ i, 0 ≤ n i) (hsum : (∑ i, n i) ≤ m) (hcard : (Fintype.card V : ℝ) ≤ m)
    (hm : 1 ≤ m) (hA : 0 ≤ A) (hA' : A ≤ 1) (hw : 0 ≤ w)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hM : |M| ≤ B*w) (hlam : |lam| ≤ L*w) (hsmall : E*m*A ≤ 1/2)
    (henv : ∀ i z, |P i z-1| ≤ E*n i*A)
    (hgap : ∀ i, |P i true-P i false+2*M| ≤ F*n i*A*|lam|) :
    |(∏ i, P i (decide (i ∈ S))) - ((∏ i, P i false)-2*M*S.card)| ≤
      (2*E*(2*B+F*L)+F*L)*m^2*A*w := by
  have hn' : 0 ≤ m := by linarith
  have sumE : (∑ i, E*n i*A) ≤ E*m*A := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hE) hA
  have sumN : ∑ i ∈ S, n i ≤ m :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hn i).trans hsum
  let err i := F*n i*A*|lam|
  have sumF : (∑ i ∈ S, err i) ≤ F*L*m*A*w := by
    simp only [err, ← Finset.sum_mul, ← Finset.mul_sum]
    calc
      _ ≤ (F*m*A)*(L*w) := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sumN hF) hA) hlam (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have factor : Real.exp (∑ i, E*n i*A)-1 ≤ 2*(E*m*A) := by
    have ee := exp_error (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hE (hn i)) hA) (sumE.trans hsmall)
    linarith
  have sz : (S.card : ℝ) ≤ m := (by exact_mod_cast S.card_le_univ : (S.card:ℝ) ≤ Fintype.card V).trans hcard
  have summ : 2*|M| * S.card + (∑ i ∈ S, err i) ≤ (2*B+F*L)*m*w := by
    have p := mul_le_mul hM sz (Nat.cast_nonneg _) (mul_nonneg hB hw)
    have q := mul_le_mul_of_nonneg_right hA' (show 0 ≤ F*L*m*w by positivity)
    nlinarith only [p,q,sumF]
  have hmain := PhaseAffine.selected_product P (fun i => E*n i*A) err S M henv hgap
  have hpos : 0 ≤ 2*|M| * S.card + (∑ i ∈ S, err i) :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hgap i))
  have term := mul_le_mul factor summ hpos (by positivity)
  have last := mul_le_mul_of_nonneg_right hm (show 0 ≤ F*L*m*A*w by positivity)
  nlinarith only [hmain,term,sumF,last]

end MostLikelyDelaunay.BlockFactors
