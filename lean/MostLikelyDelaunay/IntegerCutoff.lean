-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.TailScales

namespace MostLikelyDelaunay.IntegerCutoff

private def bisect (test : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if test mid then bisect test lo mid else bisect test (mid + 1) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem bisect_exact (test : ℕ → Bool) {key : ℕ}
    (hTest : ∀ j, 3 ≤ j → (test j = true ↔ key ≤ j))
    (lo hi : ℕ) (hlo : 3 ≤ lo) (hl : lo ≤ key) (hr : key ≤ hi) :
    bisect test lo hi = key := by
  rw [bisect]
  split
  · rename_i hlt
    let mid := (lo + hi) / 2
    have hm : lo ≤ mid ∧ mid < hi := by dsimp [mid]; omega
    change (if test mid then bisect test lo mid else bisect test (mid + 1) hi) = key
    split
    · rename_i ht
      exact bisect_exact test hTest lo mid hlo hl ((hTest mid (hlo.trans hm.1)).1 ht)
    · rename_i ht
      have fail : ¬ key ≤ mid := fun h => ht ((hTest mid (hlo.trans hm.1)).2 h)
      exact bisect_exact test hTest (mid+1) hi (by omega) (by omega) hr
  · omega
termination_by hi - lo
decreasing_by all_goals omega

def compute (A p q u v : ℕ) : ℕ :=
  let lhs := (A*v)^q
  let rhsFactor := u^q
  bisect (fun j => decide (lhs ≤ rhsFactor*j^p)) 3 (max 3 lhs)

theorem compute_eq_cutoff (A p q u v : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    compute A p q u v = TailScales.cutoff A ((p:ℝ)/q) ((u:ℝ)/v) := by
  have hγ : 0 < (p:ℝ)/q := by positivity
  have hz : 0 < (u:ℝ)/v := by positivity
  let hi := max 3 ((A*v)^q)
  have hhi : 3 ≤ hi := le_max_left ..
  have test (j : ℕ) (hj : 3 ≤ j) :
      decide ((A*v)^q ≤ u^q*j^p) = true ↔ TailScales.cutoff A ((p:ℝ)/q) ((u:ℝ)/v) ≤ j := by
    rw [decide_eq_true_eq, TailScales.cutoff_le_iff A hγ hz, and_iff_right hj]
    exact (TailScales.integer_test A j p q u v (by omega) hq hv).symm
  apply bisect_exact _ test 3 hi (by decide) (TailScales.cutoff_spec A hγ hz).1
  apply (test hi hhi).1
  apply decide_eq_true_eq.mpr
  calc
    (A*v)^q ≤ hi := le_max_right ..
    _ ≤ hi^p := le_self_pow₀ (by omega) hp.ne'
    _ ≤ u^q*hi^p := Nat.le_mul_of_pos_left _ (pow_pos hu _)

end MostLikelyDelaunay.IntegerCutoff
