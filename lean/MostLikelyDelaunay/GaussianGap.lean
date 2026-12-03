-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.SingleGaussian
import MostLikelyDelaunay.SharpBlock

namespace MostLikelyDelaunay.GaussianGap
open MeasureTheory ProbabilityTheory Filter SingleGaussian MomentWeights Probability
open OrthogonalVisibility ConstantDecoding CandidateDecoding DyadicScales DecisionCell NormalCDF
open scoped Topology

private theorem bridge :
    ∃ N : ℕ, ∀ j≥N, 4/15*(scale j)^2 ≤ CandidateScales.interaction μ (coeff (scale j) (scale j)) := by
  obtain ⟨cap,symm,V,_,_⟩ := data
  have W := weight_limit μ (measurable_gaussianPDFReal _ _) (gaussianPDFReal_nonneg _ _) cap
    (gaussianReal_of_var_ne_zero _ one_ne_zero) symm V
  rw [squaredensity,second,mul_one] at W
  have pi : Real.pi<15/4 := by
    by_contra! h
    have b := Real.monotoneOn_sin (a:=5/8) (b:=Real.pi/6) (by constructor <;> linarith)
      (by constructor <;> linarith) (by linarith)
    rw [Real.sin_pi_div_six] at b
    linarith [Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<5/8)]
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  have equality : 4*(1/(2*Real.sqrt Real.pi))^2=1/Real.pi := by
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  rw [equality] at W
  have l : (4:ℝ)/15 < 1/Real.pi := (lt_div_iff₀ hp).2 (by linarith)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (W.eventually_const_lt l)
  refine ⟨N+2,?_⟩
  intro n h
  obtain ⟨i,rfl⟩ : ∃ i,n=i+2 := ⟨n-2,by omega⟩
  exact ((lt_div_iff₀ (sq_pos_of_pos (pos i))).1 (hn i (by omega))).le

theorem gaussian_single_block_gap :
    ∃ K : ℕ, 3≤K ∧ ∀ (m ℓ : ℕ), 1≤m → 1≤ℓ → (m:ℝ)≤2^ℓ →
    ∀ {n e : ℕ} (D : Bars n e) (H : GridCellContactModel.Contacts D) (graph : SimpleGraph (Fin n)),
    Incidence graph D.low D.high → Fin n → Fintype.card (Sigma (Id D))≤m → e≤m →
      let x := scale (K*ℓ)
      Certified μ graph (cycle D x) (marked D H) (bridges D H x) (x^2) (x^2/10) := by
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨cap,symm,V,lk,uk⟩ := data
  have gm := measurable_gaussianPDFReal (0:ℝ) 1
  have h0 := gaussianPDFReal_nonneg (0:ℝ) 1
  have law : μ=volume.withDensity (fun x=>ENNReal.ofReal (g x)) := gaussianReal_of_var_ne_zero _ one_ne_zero
  let J := ∫ u,g u ∂μ
  have ⟨_,hJ,hJG⟩ := DensityNormalization.square_normalization μ g gm h0 cap law
  change 0<J at hJ
  change J≤alpha at hJG
  have lip := Truncation.cdf_lipschitz_of_domination μ (hJ.le.trans hJG) (DensityNormalization.domination μ g law cap)
  obtain ⟨r,t₁,hr,_,ht₁,ht₁4,B,raw,_,_⟩ := PaperConstants.from_density μ gm h0 cap law symm (le_refl (2:ℝ))
  let c₀ := ScalarBlock.low 2 J r
  have cp : 0<c₀ := lt_min (by norm_num) (lt_min (half_pos hJ) raw)
  obtain ⟨c,_,cr,_,cb,_,_⟩ := PaperConstants.rational_choices hJ (hJ.trans_le hJG)
    (lt_max_of_lt_left (by norm_num : (0:ℝ)<1) : 0<max 1 (2*alpha)) cp
  obtain ⟨η,hη,decode⟩ := SharpBlock.gap μ B symm lip hJ hJG hr (le_refl _)
  obtain ⟨N₁,h₁⟩ := OneBlock.field_window μ gm h0 cap law symm V lk uk
  obtain ⟨N₂,h₂⟩ := bridge
  let N := max N₁ N₂
  have cm : 0<c₀*Truncation.mean μ 1 := mul_pos cp (mean_one_pos μ)
  obtain ⟨K,hK,S⟩ := Moment.one_scale μ V (show 0<(c:ℝ) by exact_mod_cast cr) hη
    (lt_min (lt_min ht₁ (scale_pos N)) cm)
  refine ⟨K,hK,?_⟩
  intro m ℓ hm hℓ hmℓ n e D H graph inc v₀ hcells hedges
  let x := scale (K*ℓ)
  obtain ⟨cut,sep,acc⟩ := S ℓ hℓ m hmℓ
  have xn : 0<x := scale_pos _
  have xt : x<t₁ := (cut.trans_le (min_le_left ..)).trans_le (min_le_left ..)
  have nK : N≤K*ℓ := by
    by_contra! bad
    exact (not_lt_of_ge (scale_antitone bad.le)) ((cut.trans_le (min_le_left ..)).trans_le (min_le_right ..))
  have mixed : 2*(x^2/10)≤c₀*Truncation.mean μ x := by
    have smallx : x<c₀*Truncation.mean μ 1 := cut.trans_le (min_le_right ..)
    have l := mul_le_mul_of_nonneg_left (mean_lower μ xn.le (scale_le_one _)) cp.le
    nlinarith only [l,mul_lt_mul_of_pos_right smallx xn,sq_nonneg x]
  have constant : 2*(x^2/10)≤3/4*CandidateScales.interaction μ (coeff x x) := by
    have bound := h₂ (K*ℓ) ((le_max_right ..).trans nK)
    change 4/15*x^2≤_ at bound
    linarith only [bound]
  obtain ⟨fl,fu⟩ := h₁ (K*ℓ) ((le_max_left ..).trans nK)
  simp only [Rat.cast_one,one_mul] at fl fu
  have layout := Probability.layout D H inc v₀ xn le_rfl (xt.trans ht₁4).le
  have f := OneBlock.actual_field μ gm h0 cap law symm (cycle D x v₀) (marked D H v₀)
    (layout.noFix _ _) (by simp only [cycle,mark_kind]) rfl (by simp only [cycle,mark_kind]) (sq_nonneg x)
  rw [←f] at fl fu
  exact decode graph (cycle D x) (marked D H) (bridges D H x) v₀ (coeff x x) layout
    m hm hcells (by simpa using hedges) xn le_rfl xt.le cb (by positivity) mixed constant sep.le acc.le
    (sq_nonneg x) fl fu

end MostLikelyDelaunay.GaussianGap
