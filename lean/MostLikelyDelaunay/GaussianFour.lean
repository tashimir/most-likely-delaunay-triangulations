-- Supports "How misleading can the centres be?" in the paper.
import MostLikelyDelaunay.RationalOutput
import MostLikelyDelaunay.NormalCDF

namespace MostLikelyDelaunay.GaussianFour
open Reduction

def centres : Fin 4 → GridCurves.Point := ![(-1,-1),(1,-1),(0,1),(0,0)]
def centreFaces : Faces 4 := {{0,1,3},{0,2,3},{1,2,3}}

theorem centre_type :
    TypeClassifier.classify (fun i => GridCurves.realPoint (centres i)) = some centreFaces := by
  rw [← RationalOutput.correct]
  decide +kernel

private noncomputable def lo (x : ℝ) := x - x^3/6 - x^5/100
private noncomputable def hi (x : ℝ) := x - x^3/6 + x^5/100

private theorem triple_bounds {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    3*lo x-4*(hi x)^3 ≤ Real.sin (3*x) ∧ Real.sin (3*x) ≤ 3*hi x-4*(lo x)^3 := by
  have f := Real.sin_bound (x := x) (by rwa [abs_of_nonneg h])
  rw [abs_of_nonneg h] at f
  obtain ⟨a,b⟩ := abs_le.mp f
  have l : lo x ≤ Real.sin x := by unfold lo; linarith only [a]
  have u : Real.sin x ≤ hi x := by unfold hi; linarith only [b]
  have lc := (show Odd 3 by decide : Odd 3).strictMono_pow.monotone l
  have uc := (show Odd 3 by decide : Odd 3).strictMono_pow.monotone u
  rw [Real.sin_three_mul]
  exact ⟨by linarith only [l,uc],by linarith only [u,lc]⟩

private theorem arcsin_lower {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : y ∈ Set.Icc (-1:ℝ) 1)
    (h : 3*hi (x/3)-4*(lo (x/3))^3 < y) : x < Real.arcsin y := by
  apply (Real.lt_arcsin_iff_sin_lt ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩ hy).2
  have b := (triple_bounds (x := x/3) (by linarith) (by linarith)).2.trans_lt h
  rwa [show 3 * (x / 3) = x by ring] at b

private theorem arcsin_upper {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : y ∈ Set.Icc (-1:ℝ) 1)
    (h : y < 3*lo (x/3)-4*(hi (x/3))^3) : Real.arcsin y < x := by
  apply (Real.arcsin_lt_iff_lt_sin hy ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩).2
  have b := h.trans_le (triple_bounds (x := x/3) (by linarith) (by linarith)).1
  rwa [show 3 * (x / 3) = x by ring] at b

theorem arcsin_ratio :
    0.10817 < Real.arcsin (1/3) / Real.pi ∧ Real.arcsin (1/3) / Real.pi < 0.10818 := by
  have openHalf : (1/2:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have openThird : (1/3:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have half : Real.arcsin (1/2) = Real.pi/6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin]
    all_goals linarith [Real.pi_pos]
  have p := arcsin_lower (x := 0.52359) (by norm_num) (by norm_num) openHalf (by norm_num [hi,lo])
  have P := arcsin_upper (x := 0.52361) (by norm_num) (by norm_num) openHalf (by norm_num [hi,lo])
  rw [half] at p P
  have t := arcsin_lower (x := 0.339834) (by norm_num) (by norm_num) openThird (by norm_num [hi,lo])
  have T := arcsin_upper (x := 0.339842) (by norm_num) (by norm_num) openThird (by norm_num [hi,lo])
  exact ⟨(lt_div_iff₀ Real.pi_pos).mpr (by linarith), (div_lt_iff₀ Real.pi_pos).mpr (by linarith)⟩

def shift : Fin 8 → ℚ := ![-1/20,-3/80,1/20,-3/80,0,1/16,0,1/80]

theorem shift_energy : ∑ i, (shift i)^2 = 19/1600 := by
  norm_num [Fin.sum_univ_succ,shift]

theorem variation_radius : Real.sqrt (Real.cosh (19/1600)-1)/2 < 0.0042 := by
  have p := (abs_le.mp (Real.exp_bound (x := 19/1600) (by norm_num) (n := 4) (by norm_num))).2
  have m := (abs_le.mp (Real.exp_bound (x := -(19/1600)) (by norm_num) (n := 4) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at p m
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
  apply (Real.sqrt_lt' (by norm_num)).2
  rw [Real.cosh_eq]
  linarith only [p,m]

theorem intervals {p : ℝ} (convex : Bool)
    (transfer : |p - (if convex then Real.arcsin (1/3)/Real.pi else
      1/4-3/2*(Real.arcsin (1/3)/Real.pi))| ≤ Real.sqrt (Real.cosh (19/1600)-1)/2) :
    if convex then 0.1039 ≤ p ∧ p ≤ 0.1124 else 0.0835 ≤ p ∧ p ≤ 0.0920 := by
  cases convex <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals
    obtain ⟨l,u⟩ := abs_lt.mp (transfer.trans_lt variation_radius)
    obtain ⟨a,b⟩ := arcsin_ratio
    constructor <;> linarith only [a,b,l,u]

end MostLikelyDelaunay.GaussianFour
