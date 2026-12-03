-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.GaussianBoxes
import MostLikelyDelaunay.CountingGrid

namespace MostLikelyDelaunay.GridMass
open MeasureTheory Set CountingGrid GaussianBoxes RankTypes RankLaw

def window (n : ℕ) := {z : Arrays n | boxes (fun i=>((side n:ℝ)*z.1 i,(side n:ℝ)*z.2 i))}

private theorem radius {j k : ℕ} (small : j<k) : |(j:ℝ)/k|≤2 := by
  have kp : (0:ℝ)<k := by exact_mod_cast (Nat.zero_lt_of_lt small)
  have jk : (j:ℝ)≤k := by exact_mod_cast small.le
  rw [abs_of_nonneg (by positivity), div_le_iff₀ kp]
  linarith

private theorem coord {x : ℝ} {j k : ℕ} (kp : (0:ℝ)<k)
    (h : x∈cell ((j:ℝ)/k) k) : |(k:ℝ)*x-j|≤1/16 := by
  change (j:ℝ)/k-1/(16*k)≤x ∧ x≤(j:ℝ)/k+1/(16*k) at h
  rcases h with ⟨a,b⟩
  field_simp [kp.ne'] at a b
  apply abs_le.mpr
  constructor <;> linarith

theorem mass {n : ℕ} (hn : 0<n) :
    1/((n.factorial:ℝ)*countBase^n) ≤ ((law n).prod (law n)).real (window n) := by
  let k := side n
  have ks : 1≤k := by simp [k,side]
  have kr : (1:ℝ)≤k := by exact_mod_cast ks
  have kp : (0:ℝ)<k := by linarith
  have sq : k^2≤4*n := by
    dsimp only [k,side]
    have s : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr hn
    have h := Nat.sqrt_le' n
    nlinarith only [s,h, Nat.mul_self_le_mul_self s]
  have bound := planar (fun i : Fin n=>(col k i:ℝ)/k) (fun i : Fin n=>(row k i:ℝ)/k)
    (fun i=>radius (limits i).1) (fun i=>radius (limits i).2) kr (by exact_mod_cast sq)
  apply bound.trans (measureReal_mono ?_)
  rintro ⟨x,y⟩ ⟨hx,hy⟩ i
  exact ⟨coord kp (hx i (mem_univ i)),coord kp (hy i (mem_univ i))⟩

end MostLikelyDelaunay.GridMass
