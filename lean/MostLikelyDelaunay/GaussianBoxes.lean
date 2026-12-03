-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankTypes
import MostLikelyDelaunay.NormalCDF

namespace MostLikelyDelaunay.GaussianBoxes
open MeasureTheory ProbabilityTheory Set RankTypes RankLaw

noncomputable def densityFloor : ℝ := NormalCDF.alpha*Real.exp (-(9:ℝ)/2)
noncomputable def unitMass : ℝ := densityFloor/8
noncomputable def countBase : ℝ := 4*Real.exp 1/unitMass^2

theorem floor_pos : 0<densityFloor := mul_pos NormalCDF.alpha_range.1 (Real.exp_pos _)
theorem unit_pos : 0<unitMass := div_pos floor_pos (by norm_num)
theorem constant_pos : 0<countBase := div_pos (by positivity) (sq_pos_of_pos unit_pos)

noncomputable def cell (a k : ℝ) := Icc (a-1/(16*k)) (a+1/(16*k))

theorem one_coordinate {a k : ℝ} (bounded : |a|≤2) (width : 1≤k) :
    unitMass/k ≤ (gaussianReal 0 1).real (cell a k) := by
  let h : ℝ := 1/(16*k)
  have kp : 0<k := by linarith
  have hp : 0<h := by dsimp [h];positivity
  have h1 : h≤1 := by dsimp [h];rw [div_le_one (by positivity)];linarith
  have estimate (x : ℝ) (hx : x∈cell a k) : densityFloor≤gaussianPDFReal 0 1 x := by
    change a-h≤x ∧ x≤a+h at hx
    rcases abs_le.mp bounded with ⟨lo,hi⟩
    have sq : x^2 ≤ 9 := by nlinarith only [mul_nonneg (show 0≤x+3 by linarith) (show 0≤3-x by linarith)]
    rw [NormalCDF.density]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) NormalCDF.alpha_range.1.le
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun x=>gaussianPDFReal_nonneg 0 1 x))]
  have comp := setIntegral_mono_on (μ:=volume) (s:=cell a k)
    (f:=fun _ : ℝ=>densityFloor) (g:=gaussianPDFReal 0 1)
    (integrableOn_const (by unfold cell; exact measure_Icc_lt_top.ne)) (integrable_gaussianPDFReal _ _).integrableOn
    measurableSet_Icc estimate
  apply le_trans _ comp
  rw [setIntegral_const,cell,Real.volume_real_Icc_of_le (by dsimp [h] at hp;linarith),smul_eq_mul]
  unfold unitMass
  field_simp
  ring_nf
  exact le_rfl

def box {n : ℕ} (p : Fin n→ℝ) (k : ℝ) := Set.univ.pi fun i=>cell (p i) k

theorem coordinates {n : ℕ} (p : Fin n→ℝ) (bounded : ∀ i, |p i|≤2) {k : ℝ} (width : 1≤k) :
    (unitMass/k)^n ≤ (law n).real (box p k) := by
  rw [measureReal_def,box,Measure.pi_pi,ENNReal.toReal_prod]
  have prod := Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : Fin n=>unitMass/k)
    (g:=fun i=>(gaussianReal 0 1).real (cell (p i) k)) (fun _ _=>div_nonneg unit_pos.le (by linarith))
    (fun i _=>one_coordinate (bounded i) width)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,measureReal_def] using prod

theorem planar {n : ℕ} (p q : Fin n→ℝ) (px : ∀ i, |p i|≤2) (qy : ∀ i, |q i|≤2)
    {k : ℝ} (width : 1≤k) (dim : k^2≤4*(n:ℝ)) :
    1/((n.factorial:ℝ)*countBase^n) ≤ ((law n).prod (law n)).real (box p k ×ˢ box q k) := by
  have kp : 0<k := by linarith
  have np : 0<(n:ℝ) := by nlinarith [sq_pos_of_pos kp]
  have up := unit_pos
  have f : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have wx := coordinates p px width
  have wy := coordinates q qy width
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  apply le_trans _ (mul_le_mul wx wy (pow_nonneg (div_nonneg up.le kp.le) _) measureReal_nonneg)
  have stirling := (div_le_iff₀ f).mp (Real.pow_div_factorial_le_exp (x:=(n:ℝ)) np.le n)
  have expo : Real.exp (n:ℝ) = (Real.exp 1)^n := by simp [←Real.exp_nat_mul]
  rw [expo] at stirling
  have kn := pow_le_pow_left₀ (sq_nonneg k) dim n
  have bd : (k^2)^n ≤ (n.factorial:ℝ)*(4*Real.exp 1)^n := by
    rw [mul_pow] at kn ⊢
    nlinarith only [kn,mul_le_mul_of_nonneg_left stirling (show 0≤(4:ℝ)^n by positivity)]
  rw [←mul_pow,←sq,div_pow,div_pow]
  unfold countBase
  rw [div_pow]
  field_simp [up.ne',kp.ne']
  nlinarith only [bd]

end MostLikelyDelaunay.GaussianBoxes
