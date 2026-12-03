-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.WitnessGaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MostLikelyDelaunay.LawsGaussian
open EllipticLaw WitnessGaussian SingleSchedule Relative

noncomputable section

def quad (S : Matrix (Fin 2) (Fin 2) ℝ) (u : ℂ) : ℝ :=
  dotProduct ![u.re, u.im] (S.mulVec ![u.re, u.im])

def IsGaussianCov (S : Matrix (Fin 2) (Fin 2) ℝ) (ν : Measure ℂ) : Prop :=
  ∀ u : ℂ, ν.map (fun z => inner ℝ u z) = gaussianReal 0 (quad S u).toNNReal

theorem quad_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (sym : S 1 0 = S 0 1) (u : ℂ) :
    quad S u = S 0 0 * u.re ^ 2 + 2 * S 0 1 * u.re * u.im + S 1 1 * u.im ^ 2 := by
  simp only [quad, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.mulVec, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sym]
  ring

theorem quad_pos {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {u : ℂ} (hu : u ≠ 0) :
    0 < quad S u := by
  have hx : ![u.re, u.im] ≠ 0 := by
    intro h
    apply hu
    apply Complex.ext
    · simpa only [Complex.zero_re, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 0
    · simpa only [Complex.zero_im, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] using congrFun h 1
  have h := hS.dotProduct_mulVec_pos hx
  simpa only [quad, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_dotProduct,
    Matrix.dotProduct_of_isEmpty, add_zero, gt_iff_lt, star_trivial] using h

theorem posDef_facts {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    S 1 0 = S 0 1 ∧ 0 < S 0 0 ∧ 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 := by
  have sym : S 1 0 = S 0 1 := by
    have h := hS.isHermitian.apply 1 0
    simpa only [Fin.isValue, star_trivial] using h.symm
  have a := quad_pos hS (u := 1) one_ne_zero
  rw [quad_eq sym] at a
  simp only [Complex.one_re, Complex.one_im] at a
  have a' : 0 < S 0 0 := by nlinarith [a]
  have ne : (⟨-S 0 1, S 0 0⟩ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.zero_im] at this
    linarith
  have b := quad_pos hS ne
  rw [quad_eq sym] at b
  dsimp only at b
  exact ⟨sym, a', by nlinarith [b, a']⟩

theorem standard_projection : projection PlanarGaussian.law = gaussianReal 0 1 := by
  rw [WitnessGaussian.projection_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rfl

theorem law_map_inner (w : ℂ) :
    PlanarGaussian.law.map (fun z => inner ℝ w z) = gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
  rcases eq_or_ne w 0 with rfl | hw
  · have e : (fun z : ℂ => inner ℝ (0:ℂ) z) = fun _ => (0:ℝ) := by funext z; simp
    rw [e, Measure.map_const, measure_univ, one_smul]
    simp [gaussianReal_zero_var]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    obtain ⟨u, hu_def⟩ : ∃ u : ℂ, u = (‖w‖⁻¹ : ℝ) • w := ⟨_, rfl⟩
    have hu : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hg : Measurable (fun x : ℝ => ‖w‖ * x) := by fun_prop
    have hf : Measurable (fun z : ℂ => inner ℝ u z) := (continuous_const.inner continuous_id).measurable
    have e : (fun z : ℂ => inner ℝ w z) = (fun x : ℝ => ‖w‖ * x) ∘ (fun z : ℂ => inner ℝ u z) := by
      funext z
      simp only [Function.comp_apply, hu_def, real_inner_smul_left]
      rw [mul_inv_cancel_left₀ hn.ne']
    rw [e, ← Measure.map_map hg hf, common _ WitnessGaussian.rotationInvariant u hu,
      standard_projection, gaussianReal_map_const_mul]
    congr 1
    · simp
    · rw [mul_one]
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      rfl

def lower (α β δ : ℝ) (hα : α ≠ 0) (hδ : δ ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z => ⟨α * z.re, β * z.re + δ * z.im⟩
    invFun := fun w => ⟨α⁻¹ * w.re, δ⁻¹ * (w.im - β * (α⁻¹ * w.re))⟩
    map_add' := fun x y => Complex.ext (by simp only [Complex.add_re]; ring)
      (by simp only [Complex.add_re, Complex.add_im]; ring)
    map_smul' := fun r z => Complex.ext
      (by simp only [Complex.smul_re, smul_eq_mul, RingHom.id_apply]; ring)
      (by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]; ring)
    left_inv := fun z => Complex.ext
      (by show α⁻¹ * (α * z.re) = z.re; rw [inv_mul_cancel_left₀ hα])
      (by
        show δ⁻¹ * (β * z.re + δ * z.im - β * (α⁻¹ * (α * z.re))) = z.im
        rw [inv_mul_cancel_left₀ hα, show β * z.re + δ * z.im - β * z.re = δ * z.im by ring,
          inv_mul_cancel_left₀ hδ])
    right_inv := fun w => Complex.ext
      (by show α * (α⁻¹ * w.re) = w.re; rw [mul_inv_cancel_left₀ hα])
      (by
        show β * (α⁻¹ * w.re) + δ * (δ⁻¹ * (w.im - β * (α⁻¹ * w.re))) = w.im
        rw [mul_inv_cancel_left₀ hδ]
        ring) }

theorem lower_apply {α β δ : ℝ} (hα : α ≠ 0) (hδ : δ ≠ 0) (z : ℂ) :
    lower α β δ hα hδ z = ⟨α * z.re, β * z.re + δ * z.im⟩ := rfl

theorem inner_lower {α β δ : ℝ} (hα : α ≠ 0) (hδ : δ ≠ 0) (u z : ℂ) :
    inner ℝ u (lower α β δ hα hδ z) = inner ℝ (⟨α * u.re + β * u.im, δ * u.im⟩ : ℂ) z := by
  simp only [Complex.inner, lower_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem exists_factor {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    ∃ M : ℂ ≃L[ℝ] ℂ, IsGaussianCov S (PlanarGaussian.law.map M) := by
  obtain ⟨sym, ha, hD⟩ := posDef_facts hS
  obtain ⟨α, hαd⟩ : ∃ α : ℝ, α = √(S 0 0) := ⟨_, rfl⟩
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = √((S 0 0 * S 1 1 - S 0 1 ^ 2) / S 0 0) := ⟨_, rfl⟩
  have hα : α ≠ 0 := by rw [hαd]; exact (Real.sqrt_pos.2 ha).ne'
  have hδ : δ ≠ 0 := by rw [hδd]; exact (Real.sqrt_pos.2 (div_pos hD ha)).ne'
  have hα2 : α ^ 2 = S 0 0 := by rw [hαd]; exact Real.sq_sqrt ha.le
  have hδ2 : δ ^ 2 = (S 0 0 * S 1 1 - S 0 1 ^ 2) / S 0 0 := by
    rw [hδd]; exact Real.sq_sqrt (div_pos hD ha).le
  have e1 : α * (S 0 1 / α) = S 0 1 := by rw [mul_comm]; field_simp
  have e2 : (S 0 1 / α) ^ 2 = S 0 1 ^ 2 / S 0 0 := by rw [div_pow, hα2]
  have e3 : S 0 1 ^ 2 / S 0 0 + (S 0 0 * S 1 1 - S 0 1 ^ 2) / S 0 0 = S 1 1 := by
    rw [← add_div, show S 0 1 ^ 2 + (S 0 0 * S 1 1 - S 0 1 ^ 2) = S 1 1 * S 0 0 by ring,
      mul_div_assoc, div_self ha.ne', mul_one]
  have key (x y : ℝ) : (α * x + S 0 1 / α * y) * (α * x + S 0 1 / α * y) + δ * y * (δ * y) =
      S 0 0 * x ^ 2 + 2 * S 0 1 * x * y + S 1 1 * y ^ 2 := by
    calc (α * x + S 0 1 / α * y) * (α * x + S 0 1 / α * y) + δ * y * (δ * y)
        = α ^ 2 * x ^ 2 + 2 * (α * (S 0 1 / α)) * x * y + ((S 0 1 / α) ^ 2 + δ ^ 2) * y ^ 2 := by
          ring
      _ = S 0 0 * x ^ 2 + 2 * S 0 1 * x * y +
          (S 0 1 ^ 2 / S 0 0 + (S 0 0 * S 1 1 - S 0 1 ^ 2) / S 0 0) * y ^ 2 := by
          rw [hα2, e1, e2, hδ2]
      _ = S 0 0 * x ^ 2 + 2 * S 0 1 * x * y + S 1 1 * y ^ 2 := by rw [e3]
  refine ⟨lower α (S 0 1 / α) δ hα hδ, fun u => ?_⟩
  have hi : Measurable (fun z : ℂ => inner ℝ u z) := (continuous_const.inner continuous_id).measurable
  rw [Measure.map_map hi (ContinuousLinearEquiv.continuous _).measurable]
  have e : (fun z : ℂ => inner ℝ u z) ∘ (lower α (S 0 1 / α) δ hα hδ) =
      fun z => inner ℝ (⟨α * u.re + S 0 1 / α * u.im, δ * u.im⟩ : ℂ) z :=
    funext fun z => inner_lower hα hδ u z
  rw [e, law_map_inner]
  congr 2
  rw [quad_eq sym, Complex.sq_norm, Complex.normSq_apply]
  exact key u.re u.im

theorem isProbability {S : Matrix (Fin 2) (Fin 2) ℝ} {ν : Measure ℂ} (h : IsGaussianCov S ν) :
    IsProbabilityMeasure ν := by
  have h0 := h 0
  have e : (fun z : ℂ => inner ℝ (0:ℂ) z) = fun _ => (0:ℝ) := by funext z; simp
  have q0 : quad S 0 = 0 := by
    simp only [quad, Nat.succ_eq_add_one, Nat.reduceAdd, Complex.zero_re, Complex.zero_im,
      Matrix.cons_dotProduct, zero_mul, Matrix.dotProduct_of_isEmpty, add_zero]
  rw [e, Measure.map_const, q0, Real.toNNReal_zero, gaussianReal_zero_var] at h0
  constructor
  have := congrArg (fun m : Measure ℝ => m univ) h0
  simpa using this

theorem charFun_eq {S : Matrix (Fin 2) (Fin 2) ℝ} {ν μ : Measure ℂ} (hν : IsGaussianCov S ν)
    (hμ : IsGaussianCov S μ) : charFun ν = charFun μ := by
  funext t
  have hi : Measurable (fun z : ℂ => inner ℝ t z) := (continuous_const.inner continuous_id).measurable
  have key (ρ : Measure ℂ) : charFun ρ t =
      ∫ y, Complex.exp (y * Complex.I) ∂(ρ.map (fun z => inner ℝ t z)) := by
    rw [charFun_apply, integral_map hi.aemeasurable
      (by fun_prop : Continuous fun y : ℝ => Complex.exp (y * Complex.I)).aestronglyMeasurable]
    congr 1
    funext z
    rw [real_inner_comm]
  rw [key ν, key μ, hν t, hμ t]

theorem unique {S : Matrix (Fin 2) (Fin 2) ℝ} {ν μ : Measure ℂ} (hν : IsGaussianCov S ν)
    (hμ : IsGaussianCov S μ) : ν = μ := by
  have := isProbability hν
  have := isProbability hμ
  exact Measure.ext_of_charFun (charFun_eq hν hμ)

theorem gaussianCov_eq_map {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    ∃ M : ℂ ≃L[ℝ] ℂ, IsGaussianCov S (PlanarGaussian.law.map M) ∧
      ∀ ν : Measure ℂ, IsGaussianCov S ν → ν = PlanarGaussian.law.map M := by
  obtain ⟨M, hM⟩ := exists_factor hS
  exact ⟨M, hM, fun ν hν => unique hν hM⟩

theorem gaussianCov_form {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {ν : Measure ℂ}
    (hν : IsGaussianCov S ν) :
    ∃ (M : ℂ ≃L[ℝ] ℂ) (Y : Measure ℂ), EllipticHypotheses Y ∧ ν = Y.map M := by
  obtain ⟨M, _, all⟩ := gaussianCov_eq_map hS
  exact ⟨M, PlanarGaussian.law, gaussian_elliptic, all ν hν⟩

theorem gaussianCov_elliptic_reductions {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {ν : Measure ℂ}
    (hν : IsGaussianCov S ν) :
    ∃ F : Constants,
      (∀ c : ℝ, 0 < c → c ≤ 1 → ∃ k C d : ℕ, ReductionAt ν (fun _ => c) F k C d) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k C d : ℕ, ReductionAt ν (fraction ε) F k C d) := by
  obtain ⟨M, Y, hY, rfl⟩ := gaussianCov_form hS hν
  exact elliptic_reductions_of_hypotheses hY M

end

end MostLikelyDelaunay.LawsGaussian
