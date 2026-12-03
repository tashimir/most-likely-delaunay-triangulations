-- Supports "Controlling escaping sites in the reduction for heavy-tailed laws" in the paper.
import MostLikelyDelaunay.MomentWeights

namespace MostLikelyDelaunay.OneBlock
open MeasureTheory Filter MomentResponse MomentWeights Probability
open DyadicScales WeightInstances OrthogonalVisibility CandidateDecoding ConstantDecoding
open DecisionCell CellTests

theorem actual_field (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {g : ℝ → ℝ} (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    {ι : Type*} [Fintype ι] (L : LinearCycle ι) (d : ι) (ne : L.predecessor d≠d)
    {x lam : ℝ} (A : L.a d=wa .straight x) (B : L.b d=wb x) (C : L.c d=wc .straight x)
    (pos : 0≤lam) : FieldResponse.bias μ L d lam=fieldMass μ x lam := by
  let ν := BiasCalibration.zeroLaw μ L d
  have id : ν=affineLaw μ (wa .straight x) (wb x) (wc .straight x) := by
    rw [show ν=affineLaw μ (L.a d) (L.b d) (L.c d) from zeroLaw_eq_affine μ L d ne,A,B,C]
  have dom := affine_domination μ gm h0 cap hlaw (wa .straight x) (wb x) (wc .straight x)
  let : NullSingletonClass (BiasCalibration.zeroLaw μ L d) :=
    ⟨fun y => by change ν {y}=0; rw [id]; exact le_antisymm ((dom _).trans (by simp)) bot_le⟩
  have odd := BiasCalibration.bias_odd μ symm L d 0
  rw [neg_zero] at odd
  have hz : FieldResponse.bias μ L d 0=0 := by linarith
  rw [BiasCalibration.bias_eq_cdf] at hz ⊢
  change 2*ν.real (Set.Iic 0)-1=0 at hz
  change 2*ν.real (Set.Iic lam)-1=2*(affineLaw μ (wa .straight x) (wb x) (wc .straight x)).real (Set.Ioc 0 lam)
  rw [←id]
  have sets : Set.Iic lam \ Set.Iic 0=Set.Ioc 0 lam := by ext w; simp [and_comm]
  rw [←sets,measureReal_sdiff (Set.Iic_subset_Iic.mpr pos) measurableSet_Iic]
  linarith

theorem field_window (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ) (V : Integrable (fun y : ℝ => y^2) μ)
    {k : ℝ} (lk : 14/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)<k)
    (uk : k<26/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)) :
    ∃ N : ℕ, ∀ n≥N,
      let x := scale n
      let W := CandidateScales.interaction μ (coeff x x)
      7/5*W≤fieldMass μ x (k*x^2) ∧ fieldMass μ x (k*x^2)≤13/5*W := by
  let J := ∫ u,g u ∂μ
  let E := ∫ y : ℝ,y^2 ∂μ
  have hJ : 0<J := (DensityNormalization.square_normalization μ g gm h0 cap hlaw).2.1
  have hE : 0≤E := integral_nonneg (fun _=>sq_nonneg _)
  change 14/5*J*E<k at lk
  change k<26/5*J*E at uk
  have hk : 0<k := lt_of_le_of_lt (by positivity) lk
  have W := weight_limit μ gm h0 cap hlaw symm V
  have F := field_limit μ gm h0 cap hlaw hk
  have l : 7/5*(4*J^2*E)<2*J*k := by nlinarith only [mul_lt_mul_of_pos_left lk hJ]
  have u : 2*J*k<13/5*(4*J^2*E) := by nlinarith only [mul_lt_mul_of_pos_left uk hJ]
  have lo := ((W.const_mul (7/5:ℝ)).eventually_lt F l)
  have hi := (F.eventually_lt (W.const_mul (13/5:ℝ)) u)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (lo.and hi)
  refine ⟨N+2,?_⟩
  intro n bound
  obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  obtain ⟨a,b⟩ := hn i (by omega)
  dsimp only at a b ⊢
  change 7/5*(_/(t i)^2) < _/(t i)^2 at a
  change _/(t i)^2 < 13/5*(_/(t i)^2) at b
  rw [←mul_div_assoc] at a b
  exact ⟨(div_lt_div_iff_of_pos_right (sq_pos_of_pos (pos i))).1 a |>.le,
    (div_lt_div_iff_of_pos_right (sq_pos_of_pos (pos i))).1 b |>.le⟩

theorem one_block_certified (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (gm : Measurable g) {G : ℝ} (h0 : ∀ x, 0≤g x) (cap : ∀ x, g x≤G)
    (hlaw : μ=volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ) (V : Integrable (fun y : ℝ => y^2) μ)
    (k : ℚ) (lk : 14/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)<(k:ℝ))
    (uk : (k:ℝ)<26/5*(∫ u,g u ∂μ)*(∫ y : ℝ,y^2 ∂μ)) :
    ∃ (K : ℕ) (dν : ℚ), 3≤K ∧ 0<dν ∧
    ∀ (m ℓ : ℕ), 1≤m → 1≤ℓ → (m:ℝ)≤2^ℓ →
    ∀ {n e : ℕ} (D : Bars n e) (H : GridCellContactModel.Contacts D) (graph : SimpleGraph (Fin n)),
    Incidence graph D.low D.high → Fin n →
    Fintype.card (Sigma (Id D))≤m → e≤m →
    ∀ a₀ : ℚ, 0<a₀ → (a₀:ℝ)≤Truncation.mean μ 1 →
      let x := scale (K*ℓ)
      Certified μ graph (cycle D x) (marked D H) (bridges D H x)
        ((k:ℝ)*x^2) ((dν:ℝ)*((a₀:ℝ)*x)^2) := by
  let : NullSingletonClass μ := by rw [hlaw]; exact ⟨fun x=>withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  let J := ∫ u,g u ∂μ
  have ⟨_,hJ,hJG⟩ := DensityNormalization.square_normalization μ g gm h0 cap hlaw
  change 0<J at hJ
  change J≤G at hJG
  have g0 := hJ.le.trans hJG
  have lip := Truncation.cdf_lipschitz_of_domination μ g0 (DensityNormalization.domination μ g hlaw cap)
  obtain ⟨r,t₁,hr,_,ht₁,ht₁4,bounds,raw,_,_⟩ := PaperConstants.from_density μ gm h0 cap hlaw symm (le_refl (2:ℝ))
  have cp : 0<ScalarBlock.low 2 J r := lt_min (by norm_num) (lt_min (half_pos hJ) raw)
  obtain ⟨c,d,hc,_,cb,hd,db⟩ := PaperConstants.rational_choices hJ (hJ.trans_le hJG)
    (lt_max_of_lt_left (by norm_num : (0:ℝ)<1) : 0<max 1 (2*G)) cp
  have cr : 0<(c:ℝ) := by exact_mod_cast hc
  have dr : 0<(d:ℝ) := by exact_mod_cast hd
  obtain ⟨η,hη,decode⟩ := ScalarBlock.gap μ bounds symm lip hJ hJG hr (le_refl _)
  obtain ⟨N,window⟩ := field_window μ gm h0 cap hlaw symm V lk uk
  obtain ⟨K,hK,xsmall⟩ := Moment.one_scale μ V cr hη (lt_min ht₁ (scale_pos N))
  refine ⟨K,d,hK,hd,?_⟩
  intro m ℓ hm hℓ hmℓ n e D H graph inc v₀ hcells hedges a₀ ha ha'
  let x := scale (K*ℓ)
  obtain ⟨cut,sep,acc⟩ := xsmall ℓ hℓ m hmℓ
  have xn : 0<x := scale_pos _
  have xt : x<t₁ := cut.trans_le (min_le_left ..)
  have nK : N≤K*ℓ := by
    by_contra! bad
    exact (not_lt_of_ge (scale_antitone bad.le)) (cut.trans_le (min_le_right ..))
  obtain ⟨fl,fu⟩ := window (K*ℓ) nK
  have layout := Probability.layout D H inc v₀ xn le_rfl (xt.trans ht₁4).le
  have kp : 0<(k:ℝ) := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num) hJ.le) (integral_nonneg fun _=>sq_nonneg _)) lk
  have f := actual_field μ gm h0 cap hlaw symm (cycle D x v₀) (marked D H v₀)
    (layout.noFix _ _) (by simp only [cycle,mark_kind]) rfl (by simp only [cycle,mark_kind])
    (mul_nonneg kp.le (sq_nonneg x))
  rw [←f] at fl fu
  have cert := decode graph (cycle D x) (marked D H) (bridges D H x) v₀ (coeff x x) layout
    m hm hcells (by simpa using hedges) xn le_rfl xt.le cb dr db sep.le acc.le
    (mul_nonneg kp.le (sq_nonneg x)) fl fu
  apply weaken μ graph (cycle D x) (marked D H) (bridges D H x)
    (δ:=(d:ℝ)*Truncation.mean μ x*Truncation.mean μ x) _ cert
  have haR : 0<(a₀:ℝ) := by exact_mod_cast ha
  have hsmall := (mul_le_mul_of_nonneg_right ha' xn.le).trans (mean_lower μ xn.le (scale_le_one _))
  rw [mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg haR.le xn.le) hsmall 2) dr.le

end MostLikelyDelaunay.OneBlock
