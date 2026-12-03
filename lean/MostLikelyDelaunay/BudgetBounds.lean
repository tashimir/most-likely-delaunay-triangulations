-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.SampleSize

namespace MostLikelyDelaunay.BudgetBounds
open SampleSize

theorem draws_upper {ε δ : ℚ} (ep : 0<ε) (es : ε≤1) (dp : 0<δ) (ds : δ≤1) :
    (draws ε δ:ℝ) ≤ (66/(ε:ℝ)^2)*(Real.log (2/(δ:ℝ))/Real.log 2) := by
  have e : (0:ℝ)<ε := by exact_mod_cast ep
  have d : (0:ℝ)<δ := by exact_mod_cast dp
  have e1 : (ε:ℝ)≤1 := by exact_mod_cast es
  have d1 : (δ:ℝ)≤1 := by exact_mod_cast ds
  let L := Real.log (2/(δ:ℝ))/Real.log 2
  have l : 1≤L := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
    rw [one_mul,Real.log_le_log_iff (by norm_num) (by positivity)]
    exact (le_div_iff₀ d).2 (by linarith)
  have e2 : (ε:ℝ)^2≤1 := by nlinarith [mul_nonneg e.le (sub_nonneg.mpr e1)]
  have p := (Nat.ceil_lt_add_one (show 0≤32/(ε:ℝ)^2 by positivity)).le
  have bound : (⌈32/(ε:ℝ)^2⌉₊:ℝ)≤33/(ε:ℝ)^2 := by
    apply p.trans
    field_simp
    linarith only [e2]
  have boundL : (⌈L⌉₊:ℝ)≤2*L := by linarith only [l,(Nat.ceil_lt_add_one (show 0≤L by linarith)).le]
  rw [draws_exact dp,Nat.cast_mul]
  calc
    _ ≤ (33/(ε:ℝ)^2)*(2*L) := mul_le_mul bound boundL (by positivity) (by positivity)
    _ = _ := by dsimp [L];ring

theorem bins_upper {n : ℕ} (hn : 0<n) {ε : ℚ} (ep : 0<ε) (es : ε≤1) :
    (bins n ε:ℚ) < 8*(n:ℚ)^4/ε := by
  unfold bins
  push_cast
  rcases h : indexBits n ε with _|k
  · rw [pow_zero,lt_div_iff₀ ep,one_mul]
    have g : (1:ℚ)≤n := by exact_mod_cast hn
    linarith only [es,one_le_pow₀ g (n:=4)]
  · have prev : (2:ℚ)^k<4*(n:ℚ)^4/ε := lt_of_not_ge (fun bad=>by
      have used := (bins_spec n ε k).2 bad
      omega)
    rw [pow_succ,lt_div_iff₀ ep]
    have h1:=(lt_div_iff₀ ep).1 prev
    linarith only [show (2:ℚ)^k*2*ε=2*(2^k*ε) by ring,h1]

end MostLikelyDelaunay.BudgetBounds
