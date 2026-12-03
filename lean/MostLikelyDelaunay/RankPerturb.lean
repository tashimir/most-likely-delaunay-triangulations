-- Supports "Certified probability intervals for four Gaussian sites" in the paper.
import MostLikelyDelaunay.RationalMode
import MostLikelyDelaunay.CountingComparison

namespace MostLikelyDelaunay.RankPerturb
open LineDensity LinePath MeasureTheory Filter RationalMode TieWitness GaussianShift
open Reduction IncirclePolynomial

noncomputable def means (n : ℕ) : Vector (n+n) :=
  Fin.append (fun i : Fin n => ((i.val:ℝ)+1)/(n.factorial:ℝ)^3)
    (fun i : Fin n => ((i.val:ℝ)+1)^2/(n.factorial:ℝ)^3)

theorem even (n : ℕ) (T : Faces n) : (fun x : Vector (n+n)=>-x) ⁻¹' event T=event T := by
  ext x
  have eqn := GaussianFourEvent.classifier_frame (sites x) (by norm_num : (-1:ℝ)≠0) (0,0)
  change TypeClassifier.classify (sites (-x))=some T ↔ TypeClassifier.classify (sites x)=some T
  change TypeClassifier.classify (fun i=>(-1*(sites x i).1+0,-1*(sites x i).2+0))=_ at eqn
  have e : sites (-x)=(fun i=>(-1*(sites x i).1+0,-1*(sites x i).2+0)) := by funext i; simp [sites]
  rw [e,eqn]

private theorem cosh {a : ℝ} (pos : 0≤a) (small : a≤1) : Real.sqrt (Real.cosh a-1)/2 ≤ a := by
  have unit : |a|≤1 := by rwa [abs_of_nonneg pos]
  have plus := (abs_le.mp (Real.exp_bound (x:=a) unit (n:=2) (by norm_num))).2
  have minus := (abs_le.mp (Real.exp_bound (x:=-a) (by simpa) (n:=2) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_of_nonneg pos] at plus minus
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  rw [Real.cosh_eq]
  nlinarith only [plus,minus,sq_nonneg a]

private theorem coordinate {n : ℕ} (hn : 1≤n) (i : Fin (n+n)) :
    0≤means n i ∧ means n i≤(n:ℝ)^2/(n.factorial:ℝ)^3 := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [means,Fin.append_left]
    have r : (j:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact ⟨by positivity,div_le_div_of_nonneg_right
      (r.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr n1)])) (by positivity)⟩
  · rw [means,Fin.append_right]
    have r : (j:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨by positivity,div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) r _) (by positivity)⟩

theorem uniformly_close : ∀ᶠ n : ℕ in atTop, ∀ T : Faces n,
    |prob (means n) T-prob (0 : Vector (n+n)) T| ≤ (n:ℝ)^3/(n.factorial:ℝ)^3 := by
  filter_upwards [CountingComparison.factorial_dominates 2 1 (by norm_num) (by norm_num) 3,
    eventually_ge_atTop 1] with n huge hn
  simp only [one_pow,mul_one] at huge
  have ff : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have one : 1≤(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have nn : 1≤(n:ℝ) := by exact_mod_cast hn
  have f3 : (n.factorial:ℝ)≤(n.factorial:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤3 by decide)
  have square : 2*(n:ℝ)^2 ≤ n.factorial^3 := by
    nlinarith only [huge,f3,mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr nn)]
  let h := (n:ℝ)^2 / (n.factorial:ℝ)^3
  have energyBound : energy (means n) ≤ (n+n:ℕ)*h^2 := by
    calc
      _ ≤ ∑ _i : Fin (n+n), h^2 := Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (coordinate hn i).1 (coordinate hn i).2 2)
      _ = _ := by simp
  have bound : energy (means n) ≤ (n:ℝ)^3/(n.factorial:ℝ)^3 := by
    apply energyBound.trans
    dsimp [h]
    push_cast
    field_simp
    nlinarith only [square]
  have small : energy (means n) ≤ 1 := by apply bound.trans; apply (div_le_one (by positivity)).2; linarith only [huge,f3,pow_nonneg (show (0:ℝ)≤n by positivity) 3]
  have pos : 0≤energy (means n) := Finset.sum_nonneg (fun i _=>sq_nonneg (means n i))
  intro T
  exact (even_event (means n) (TieWitness.measurable_event _) (even n T)).trans ((cosh pos small).trans bound)

end MostLikelyDelaunay.RankPerturb
