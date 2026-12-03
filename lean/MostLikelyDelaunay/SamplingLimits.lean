-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.SamplingBudget
import MostLikelyDelaunay.LatticeNormalize

namespace MostLikelyDelaunay.SamplingLimits
open SampleSize SamplingBudget LayoutCode

def cap (n b : ℕ) := 8*(n+1)^4*(b+1)
def capOp : Op (ℕ×ℕ) ℕ :=
  let m:=fst.add (konst 1)
  let sq:=(m.pair m).comp LatticeNormalize.mulU
  let fourth:=(sq.pair sq).comp LatticeNormalize.mulU
  ((((konst 8).pair fourth).comp LatticeNormalize.mulU).pair (snd.add (konst 1))).comp LatticeNormalize.mulU

theorem cap_val (n b : ℕ) : capOp.val (n,b)=cap n b := by
  change 8*(((n+1)*(n+1))*((n+1)*(n+1)))*(b+1)=_
  unfold cap;ring

theorem pos_index {n : ℕ} (hn:0<n) {ε : ℚ} (he:0<ε) (het:ε≤1) : 0 < indexBits n ε := by
  by_contra! bad
  have h:=(bins_spec n ε 0).1 bad
  rw [pow_zero,div_le_iff₀ he,one_mul] at h
  have one:(1:ℚ)≤n:=by exact_mod_cast hn
  linarith only [h,one_le_pow₀ one (n:=4),het]

theorem fits_draws {n : ℕ} (hn:0<n) {ε δ : ℚ} (he:0<ε) (het:ε≤1) :
    draws ε δ≤bits n ε δ := by
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (pos_index hn he het))

theorem fits_bins {n : ℕ} (hn:0<n) {ε δ : ℚ} (he:0<ε) (het:ε≤1) (hd:0<δ) (hdt:δ<1) :
    bins n ε≤cap n (bits n ε δ) := by
  have inv : 1/ε ≤ (draws ε δ:ℚ) := by
    have h : 1/ε ≤ 32/ε^2 := by
      field_simp
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr het)]
    have h' : ⌈32/ε^2⌉₊ ≤ draws ε δ :=
      Nat.le_mul_of_pos_right _ (by have := confidence_two hd hdt;omega)
    exact h.trans ((Nat.le_ceil _).trans (by exact_mod_cast h'))
  have hb := BudgetBounds.bins_upper hn he het
  rw [div_eq_mul_inv] at hb
  rw [one_div] at inv
  have ab := fits_draws (δ:=δ) hn he het
  have h1 : bins n ε ≤ 8*n^4*bits n ε δ := by
    exact_mod_cast hb.le.trans (mul_le_mul_of_nonneg_left
      (inv.trans (by exact_mod_cast ab : (draws ε δ:ℚ) ≤ (bits n ε δ:ℚ))) (by positivity))
  exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega))

def measure (n l : ℕ) (ε δ : ℚ) := n+l+⌈1/ε⌉₊+confidence δ+1

theorem bits_poly {n : ℕ} (hn:0<n) (l : ℕ) {ε δ : ℚ} (he:0<ε) (het:ε≤1) :
    bits n ε δ ≤ 512*(measure n l ε δ)^9 := by
  let W:=measure n l ε δ
  have hn' : n≤W := by dsimp [W,measure];omega
  have hc : confidence δ≤W := by dsimp [W,measure];omega
  have hi : ⌈1/ε⌉₊≤W := by dsimp [W,measure];omega
  have inv : (1/ε:ℚ)≤W := (Nat.le_ceil _).trans (by exact_mod_cast hi)
  have p:⌈32/ε^2⌉₊ ≤ 32*W^2 := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [show (32:ℚ)/ε^2=32*(1/ε)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) inv 2) (by norm_num)
  have k : indexBits n ε ≤ 8*W^5 := by
    have b:=BudgetBounds.bins_upper hn he het
    have t : bins n ε≤8*n^4*W := by
      rw [div_eq_mul_inv] at b
      rw [one_div] at inv
      exact_mod_cast b.le.trans (mul_le_mul_of_nonneg_left inv (by positivity))
    have h : indexBits n ε < 2^(indexBits n ε) := Nat.lt_two_pow_self
    calc
      indexBits n ε ≤ bins n ε := h.le
      _ ≤ _ := t
      _ ≤ 8*W^4*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _))
      _ = _ := by ring
  change (⌈32/ε^2⌉₊*confidence δ)*((n+n)*indexBits n ε) ≤ 512*W^9
  exact (Nat.mul_le_mul (Nat.mul_le_mul p hc) (Nat.mul_le_mul (Nat.add_le_add hn' hn') k)).trans
    (by ring_nf; rfl)

end MostLikelyDelaunay.SamplingLimits
