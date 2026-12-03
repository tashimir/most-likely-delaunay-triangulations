-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullConditional
import MostLikelyDelaunay.HullCalibration

namespace MostLikelyDelaunay.HullTuningDensity
open MeasureTheory ProbabilityTheory Set IncirclePolynomial NormalCDF HullCapMass
open HullAntiConcentration HullCapIntegral HullConditional

theorem alpha_bounds : 1/3≤alpha ∧ alpha≤1/2 := by
  have a : 2≤Real.sqrt (2*Real.pi) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [Real.two_le_pi])
  have b : Real.sqrt (2*Real.pi)≤3 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [Real.pi_le_four]⟩
  unfold alpha
  constructor
  · rw [←one_div];exact one_div_le_one_div_of_le (by linarith) b
  · rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) a

theorem odds_bracket {x : ℝ} (lo : 0≤x) (hi : x≤1/7) :
    phi (-(1/4)) < Real.exp (-x)/(1+Real.exp (-x)) ∧
    Real.exp (-x)/(1+Real.exp (-x)) ≤ phi 0 := by
  have ar : 31/128 ≤ NormalCDF.area (1/4) := by
    have h : (∫ t in (0:ℝ)..1/4, (31/32:ℝ)) ≤ ∫ t in (0:ℝ)..1/4,Real.exp (-(t^2)/2) := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) ..)
      intro t ht
      change 0≤t ∧ t≤1/4 at ht
      have s : t^2≤(1/4:ℝ)^2:=pow_le_pow_left₀ ht.1 ht.2 2
      linarith [Real.add_one_le_exp (-(t^2)/2)]
    norm_num [intervalIntegral.integral_const] at h
    exact h
  have den : 0<1+Real.exp (-x) :=by positivity
  have f := alpha_bounds.1
  have ex := Real.add_one_le_exp (-x)
  have ex1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr lo)
  constructor
  · rw [symmetry,integral_formula]
    have aa:=mul_le_mul f ar (by norm_num) alpha_range.1.le
    apply lt_of_lt_of_le (b:=6/13)
    · linarith
    · apply (le_div_iff₀ den).2;linarith
  · rw [at_zero];apply (div_le_iff₀ den).2;linarith

theorem opening_lower (F : Frame) (hs : |F.shift|≤1/4) : 1/3≤standardPair.real (opened F) := by
  have root := alpha_bounds.2
  have L:=Truncation.cdf_lipschitz_of_density (gaussianReal 0 1) (G:=1/2) (by norm_num)
    (gaussianPDF 0 1) (gaussianReal_of_var_ne_zero _ one_ne_zero) (ae_of_all _ (fun a=>?_)) F.shift 0
  · change |phi F.shift-phi 0|≤1/2*|F.shift-0| at L
    rw [at_zero,sub_zero,abs_le] at L
    rw [opening_probability];linarith [L.1]
  apply ENNReal.ofReal_le_ofReal
  rw [density]
  have ex : Real.exp (-(a^2)/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg a])
  exact (mul_le_mul_of_nonneg_left ex alpha_range.1.le).trans (by simpa using root)

theorem pdf_le (x : Point) : pdf x≤1/4 :=by
  have h:=pow_le_pow_left₀ alpha_range.1.le alpha_bounds.2 2
  have e:Real.exp (-(x.1^2+x.2^2)/2)≤1:=Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x.1,sq_nonneg x.2])
  dsimp [HullCapMass.pdf];nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg alpha)]

theorem pdf_floor {U : ℕ} {p : Point} (hp : p.1^2+p.2^2 ≤ (U:ℝ)^2) :
    1/(2:ℝ)^(U^2+4)≤pdf p := by
  have half : Real.exp (1/2)≤2 :=by
    have k := Real.exp_one_lt_d9
    have sq : (Real.exp (1/2))^2=Real.exp 1 := by rw [sq,←Real.exp_add];norm_num
    nlinarith [Real.exp_pos (1/2)]
  have pw:=pow_le_pow_left₀ (Real.exp_pos _).le half (U^2)
  rw [←Real.exp_nat_mul] at pw
  have ev : 1/(2:ℝ)^(U^2) ≤ Real.exp (-(p.1^2+p.2^2)/2) := by
    rw [show -(p.1^2+p.2^2)/2= -((p.1^2+p.2^2)/2) by ring,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    apply (Real.exp_le_exp.2 ?_).trans pw
    push_cast; linarith
  have a:1/16≤alpha^2 :=by nlinarith [alpha_bounds.1,sq_nonneg (alpha-1/3)]
  have z:=mul_le_mul a ev (by positivity) (sq_nonneg alpha)
  change _ ≤ alpha^2*Real.exp _
  apply le_trans (b:=(1/16)*(1/(2:ℝ)^(U^2))) _ z
  rw [pow_add];ring_nf;exact le_refl _

def goodDraw : Set Point := Icc (1:ℝ) (3/2) ×ˢ Icc (-1:ℝ) 1

theorem good_probability : 1/100 < standardPair.real goodDraw :=by
  have V : (volume : Measure Point).real goodDraw=1 :=by
    rw [goodDraw,Measure.volume_eq_prod,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]
    simp [Real.volume_Icc]
    norm_num
  have dens : ∀p∈goodDraw,(1/81:ℝ) ≤ pdf p :=by
    intro p hp
    obtain ⟨hx,hy⟩:=hp
    have xx : p.1^2≤(3/2:ℝ)^2 :=by apply pow_le_pow_left₀ (by linarith [hx.1]) hx.2
    have yy : p.2^2≤1 :=by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤p.2+1 by linarith [hy.1])]
    have e : Real.exp ((p.1^2+p.2^2)/2) ≤9 :=by
      calc _ ≤ Real.exp (2*1) :=Real.exp_le_exp.2 (by linarith)
           _ = Real.exp 1 ^2 := by rw [show (2:ℝ)*1=(2:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
           _ ≤ 9 :=by nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1,sq_nonneg (3-Real.exp 1)]
    have f : 1/9 ≤ Real.exp (-(p.1^2+p.2^2)/2) :=by
      rw [show -(p.1^2+p.2^2)/2= -((p.1^2+p.2^2)/2) by ring,Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) e
    have a : (1/9:ℝ)≤alpha^2 :=by nlinarith [alpha_bounds.1,sq_nonneg (alpha-1/3)]
    exact (by norm_num : (1/81:ℝ)≤(1/9)*(1/9)).trans (mul_le_mul a f (by norm_num) (sq_nonneg alpha))
  have integ : IntegrableOn HullCapMass.pdf goodDraw :=by
    apply Continuous.continuousOn _ |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    unfold HullCapMass.pdf;fun_prop
  have gm:MeasurableSet goodDraw:=measurableSet_Icc.prod measurableSet_Icc
  have vo : volume goodDraw ≠ ⊤ :=(IsCompact.prod isCompact_Icc isCompact_Icc).measure_ne_top
  have bound:=setIntegral_mono_on (f:=fun _ : Point=>(1/81:ℝ)) (integrableOn_const vo) integ gm dens
  have pr:=density_integral goodDraw (fun _=>1)
  simp only [setIntegral_const,smul_eq_mul,mul_one,V] at bound pr
  linarith
end MostLikelyDelaunay.HullTuningDensity
