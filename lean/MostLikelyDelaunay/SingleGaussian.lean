-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.OneBlock
import MostLikelyDelaunay.NormalCDF

namespace MostLikelyDelaunay.SingleGaussian
open MeasureTheory ProbabilityTheory NormalCDF Probability
open OrthogonalVisibility ConstantDecoding CandidateDecoding DyadicScales
open scoped ENNReal

noncomputable abbrev μ := gaussianReal 0 1
noncomputable abbrev g := gaussianPDFReal 0 1

theorem second : (∫ x : ℝ,x^2 ∂μ)=1 := by
  have h := variance_fun_id_gaussianReal (μ:=(0:ℝ)) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] using h

theorem squaredensity : (∫ x,g x ∂μ)=1/(2*Real.sqrt Real.pi) := by
  have h0 := gaussianPDFReal_nonneg (0:ℝ) 1
  have bound (x : ℝ) : g x≤alpha := by
    rw [show g x=alpha*Real.exp (-(x^2)/2) from density x]
    exact mul_le_of_le_one_right alpha_range.1.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  have eqn := (DensityNormalization.square_normalization μ g (measurable_gaussianPDFReal _ _)
    h0 bound (gaussianReal_of_var_ne_zero _ one_ne_zero)).1
  have f (x : ℝ) : g x ^2=alpha^2*Real.exp (-(1:ℝ)*x^2) := by
    rw [show g x=alpha*Real.exp (-(x^2)/2) from density x,mul_pow,pow_two (Real.exp _),←Real.exp_add]
    congr 2
    ring
  rw [eqn]
  simp_rw [f]
  rw [integral_const_mul,integral_gaussian,div_one]
  unfold alpha
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

theorem data :
    (∀ x, g x≤alpha) ∧ MeasurePreserving (fun x : ℝ => -x) μ μ ∧
    Integrable (fun y : ℝ=>y^2) μ ∧
    14/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)<((1:ℚ):ℝ) ∧
    ((1:ℚ):ℝ)<26/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ) := by
  have p := Real.pi_pos
  have s := Real.sqrt_pos.mpr p
  have sq := Real.sq_sqrt p.le
  have lower : 7/5 < Real.sqrt Real.pi := by nlinarith only [Real.two_le_pi,sq,s]
  have upper : Real.sqrt Real.pi < 13/5 := by nlinarith only [Real.pi_le_four,sq,s]
  have l : 14/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)<((1:ℚ):ℝ) := by
    rw [squaredensity,second,mul_one,mul_one_div];norm_cast
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have u : ((1:ℚ):ℝ)<26/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ) := by
    rw [squaredensity,second,mul_one,mul_one_div];norm_cast
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have V : Integrable (fun y : ℝ=>y^2) μ :=
    (show MemLp id 2 μ from memLp_id_gaussianReal 2).integrable_sq
  refine ⟨?_,⟨measurable_neg,by simpa using (gaussianReal_map_neg (μ:=0) (v:=1))⟩,V,l,u⟩
  intro x
  rw [show g x=alpha*Real.exp (-(x^2)/2) from density x]
  exact mul_le_of_le_one_right alpha_range.1.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

theorem one_block :
    ∃ (K : ℕ) (d : ℚ), 3≤K ∧ 0<d ∧
    ∀ (m ℓ : ℕ), 1≤m → 1≤ℓ → (m:ℝ)≤2^ℓ →
    ∀ {n e : ℕ} (D : Bars n e) (H : GridCellContactModel.Contacts D) (graph : SimpleGraph (Fin n)),
    Incidence graph D.low D.high → Fin n → Fintype.card (Sigma (Id D))≤m → e≤m →
    ∀ a : ℚ, 0<a → (a:ℝ)≤Truncation.mean μ 1 →
      let x := scale (K*ℓ)
      Certified μ graph (cycle D x) (marked D H) (bridges D H x)
        (x^2) ((d:ℝ)*((a:ℝ)*x)^2) := by
  obtain ⟨bound,symm,V,l,u⟩ := data
  have h := OneBlock.one_block_certified μ (measurable_gaussianPDFReal _ _) (gaussianPDFReal_nonneg _ _)
    bound (gaussianReal_of_var_ne_zero _ one_ne_zero) symm V 1 l u
  simpa only [Rat.cast_one,one_mul] using h

end MostLikelyDelaunay.SingleGaussian
