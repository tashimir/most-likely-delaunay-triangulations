-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.LocalMeans

open MeasureTheory

namespace MostLikelyDelaunay.Parity

theorem cdf_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (t : ℝ) :
    LocalMeans.cdf μ (-t) = 1 - LocalMeans.cdf μ t := by
  have pre : (fun x : ℝ => -x) ⁻¹' Set.Iic (-t) = Set.Ici t := by
    ext x
    simp
  calc
    LocalMeans.cdf μ (-t) = (Measure.map (fun x : ℝ => -x) μ).real (Set.Iic (-t)) := by
      rw [hsym.map_eq]
      rfl
    _ = μ.real (Set.Ici t) := by
      simp only [measureReal_def, Measure.map_apply hsym.measurable measurableSet_Iic, pre]
    _ = μ.real (Set.Ioi t) := measureReal_congr Ioi_ae_eq_Ici.symm
    _ = 1 - LocalMeans.cdf μ t := by
      rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
      rfl

private theorem flip_prod {κ : Type*} (A : Finset κ) (f g : κ → ℝ)
    (h : ∀ i ∈ A, g i = -f i) :
    (∏ i ∈ A, g i) = (-1 : ℝ) ^ A.card * (∏ i ∈ A, f i) := by
  calc
    _ = ∏ i ∈ A, (-1 : ℝ) * f i := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [h i hi]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem main_flip {ι : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (a : ι → ℝ) (i : ι) (u : ι → ℝ) :
    BridgeTerms.mainPart (LocalMeans.cdf μ) a i (-u) =
      -BridgeTerms.mainPart (LocalMeans.cdf μ) a i u := by
  simp only [BridgeTerms.mainPart, Pi.neg_apply, mul_neg, cdf_neg μ hsym]
  ring

private theorem corr_flip {ι : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (pred : ι → ι) (a b c θ : ι → ℝ) (i : ι) (hθ : θ i = 0) (u : ι → ℝ) (v : ℝ) :
    BridgeTerms.correction (LocalMeans.cdf μ) pred a b c θ i (-u) (-v) =
      -BridgeTerms.correction (LocalMeans.cdf μ) pred a b c θ i u v := by
  unfold BridgeTerms.correction
  simp only [Pi.neg_apply, hθ, add_zero, mul_neg, ← neg_add, cdf_neg μ hsym, main_flip μ hsym]
  ring

theorem odd_term_integral_zero {ι β : Type*} [Fintype ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (B C : β → ι) (a' b' c' : β → ℝ)
    (pred : ι → ι) (a b c θ : ι → ℝ) (K H : Finset ι) (X : Finset β)
    (hfield : ∀ i ∈ K, θ i = 0) (hodd : Odd (K.card + H.card + X.card)) :
    (∫ z, BridgeTerms.term μ B C a' b' c' (BridgeTerms.correction (LocalMeans.cdf μ) pred a b c θ)
      (BridgeTerms.mainPart (LocalMeans.cdf μ) a) K H X z
      ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)) = 0 := by
  let π := Measure.pi fun _ : ι => μ
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.neg ℝ)
  have hπ : MeasurePreserving e π π :=
    measurePreserving_pi (fun _ : ι => μ) (fun _ : ι => μ) (fun _ => hsym)
  let F := e.prodCongr e
  have hp : MeasurePreserving F (π.prod π) (π.prod π) := hπ.prod hπ
  let d := BridgeTerms.correction (LocalMeans.cdf μ) pred a b c θ
  let m := BridgeTerms.mainPart (LocalMeans.cdf μ) a
  let T := BridgeTerms.term μ B C a' b' c' d m K H X
  have ht : (fun z => T (F z)) = fun z => -T z := by
    funext z
    rcases z with ⟨u,v⟩
    let r (w : ι → ℝ) (x : β) := Bridge.response μ (a' x) (b' x) (c' x) (w (B x), w (C x))
    change ((∏ i ∈ K, d i (-u) (-(v i))) * ∏ i ∈ H, m i (-u)) * (∏ x ∈ X, r (-v) x) =
      -(((∏ i ∈ K, d i u (v i)) * ∏ i ∈ H, m i u) * ∏ x ∈ X, r v x)
    rw [flip_prod K (fun i => d i u (v i)) _ (fun i hi =>
          corr_flip μ hsym pred a b c θ i (hfield i hi) u (v i)),
        flip_prod H (fun i => m i u) _ (fun i _ => main_flip μ hsym a i u),
        flip_prod X (r v) (r (-v)) (fun x _ => Bridge.response_odd hsym (a' x) (b' x) (c' x) _ _)]
    have hpows : ((-1 : ℝ) ^ K.card * (-1) ^ H.card) * (-1) ^ X.card = -1 := by
      rw [← pow_add, ← pow_add]
      exact hodd.neg_one_pow
    calc
      _ = (((-1 : ℝ) ^ K.card * (-1) ^ H.card) * (-1) ^ X.card) *
          (((∏ i ∈ K, d i u (v i)) * ∏ i ∈ H, m i u) * ∏ x ∈ X, r v x) := by ring
      _ = _ := by rw [hpows, neg_one_mul]
  have h := hp.integral_comp' T
  rw [show (∫ z, T (F z) ∂π.prod π) = ∫ z, -T z ∂π.prod π from congrArg _ ht, integral_neg] at h
  change (∫ z, T z ∂π.prod π) = 0
  linarith

end MostLikelyDelaunay.Parity
