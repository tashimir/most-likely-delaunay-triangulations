-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.ScalarLayout
import MostLikelyDelaunay.BlockMarginals
import MostLikelyDelaunay.BlockSmallness
import MostLikelyDelaunay.BlockModes

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.ScalarBlock

open CellTests BlockLaw Truncation CandidateScales NonconstantBlock

noncomputable abbrev low (C₀ J r : ℝ) := min (1/2) (min (J/2) (11*J/12*min r (1/C₀)))

theorem gap (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {C₀ J r G t₁ : ℝ} (B : UniformWeights.Bounds μ C₀ J r G t₁)
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hLip : ∀ x y, |LocalMeans.cdf μ x-LocalMeans.cdf μ y| ≤ G*|x-y|)
    (hJ : 0 < J) (hJG : J ≤ G) (hr : 0 < r) (hC₀ : 2 ≤ C₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
      {C : V → Type} [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]
      (graph : SimpleGraph V) (g : (v : V) → LinearCycle (C v)) (d : (v : V) → C v)
      (h : Bridges (Sigma C) I) (v₀ : V) (co : Coefficients) {t s : ℝ}
      (_ : ScalarLayout.Layout graph g d h v₀ co C₀ t s)
      (m : ℕ), 1 ≤ m → Fintype.card (Sigma C) ≤ m → Fintype.card I ≤ m →
      0 < s → s ≤ t → t ≤ t₁ → ∀ {c₁ dν lam : ℝ},
      c₁ ≤ low C₀ J r*J/(250*G*(max 1 (C₀*G))^2) → 0 < dν → dν ≤ (low C₀ J r)^2/2 →
      joint μ t s ≤ c₁*mean μ t → (m:ℝ)^2*mean μ t ≤ η →
      0 ≤ lam → 7/5*CandidateScales.interaction μ co ≤ FieldResponse.bias μ (g v₀) (d v₀) lam →
      FieldResponse.bias μ (g v₀) (d v₀) lam ≤ 13/5*CandidateScales.interaction μ co →
      let F := fieldCycles g d (-lam)
      let p := BlockModes.mass μ F h
      let δ := dν*mean μ t*mean μ s
      ∀ mode, (∀ u, p u ≤ p mode) → LinearDecoding.correct graph d mode ∧
        ∀ u, ¬ LinearDecoding.correct graph d u →
          p u ≤ p mode-2*δ/2^Fintype.card (Sigma C ⊕ I) ∧ p u ≤ (1-δ)*p mode := by

  let c := low C₀ J r
  let D := max 1 (C₀*G)
  let H := 4*D^2
  let L := 6*D^2/J
  let B₀ := 13/5*H
  let E := BlockMarginals.envelope D G D
  let F₀ := BlockMarginals.phaseError D G
  let Kp := BlockMarginals.productError E F₀ L B₀
  let Rb := BridgeRemainder.constant D
  have hG := hJ.trans_le hJG
  have hC : 0 < C₀ := by linarith
  have hc : 0 < c := by dsimp [c,low]; positivity
  have hcHalf : c ≤ 1/2 := min_le_left ..
  have hcJ : c ≤ J/2 := (min_le_right ..).trans (min_le_left ..)
  have hcRaw : c ≤ 11*J/12*min r (1/C₀) := (min_le_right ..).trans (min_le_right ..)
  have hD1 : 1 ≤ D := le_max_left ..
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hGD : G ≤ D := (by nlinarith only [mul_le_mul_of_nonneg_right hC₀ hG.le, hG.le] : G ≤ C₀*G).trans (le_max_right ..)
  have hH : 0 < H := by dsimp [H]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hE : 0 ≤ E := by dsimp [E,BlockMarginals.envelope]; positivity
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀,BlockMarginals.phaseError]; positivity
  have hKp : 0 ≤ Kp := by dsimp [Kp,BlockMarginals.productError]; positivity
  have hRb : 0 ≤ Rb := by dsimp [Rb,BridgeRemainder.constant]; positivity
  obtain ⟨η₀,hη₀,bud⟩ := BlockSmallness.exists_budget hD.le hE hKp hRb hH.le hc
  let near := 11*J/6*r/(2*B₀)
  have hnear : 0 < near := by dsimp [near]; positivity
  refine ⟨min η₀ near, lt_min hη₀ hnear, ?_⟩
  intro V I _ _ _ C _ _ graph g d h v₀ co t s layout m hm1 hm hi hs hst ht
    c₁ dν lam hc₁ hdν hdκ sep hsmall hlam hlo hhi
  let A := mean μ t
  let A' := mean μ s
  let w := joint μ t s
  let wB := BridgeWeights.weight μ co.ca co.cb co.cc co.ba (-co.bc) co.bb
  let wC := BridgeWeights.weight μ co.ca co.cb co.cc co.ba co.bb co.bc
  let W := CandidateScales.interaction μ co
  let M := FieldResponse.bias μ (g v₀) (d v₀) lam
  have wpos : 0 < w := BridgeWeights.joint_pos μ (hs.trans_le hst) hs
  have wA' : w ≤ A' := joint_le_mean_right μ (hs.le.trans hst) hs.le
  have wA := wA'.trans (mean_mono μ hs.le (hs.le.trans hst) hst)
  have hA : 0 < A := wpos.trans_le wA
  have hA' : 0 < A' := wpos.trans_le wA'
  have hA1 : A ≤ 1 := mean_le_one μ (hs.le.trans hst)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have sm := bud hm' wpos.le wA hA1 (hsmall.trans (min_le_left ..))
  have R := layout.range
  have bb0 := (div_pos hs hC).le.trans R.bridge_b_lo
  have bc0 := (div_pos hs hC).le.trans R.bridge_c_lo

  have bnd₁ := B.bridge hs hst ht R.corner_a R.corner_b R.corner_c_lo R.corner_c_hi
    R.bridge_a (by simpa [abs_of_nonneg bc0] using R.bridge_c_hi : |-co.bc| ≤ C₀*s) R.bridge_b_lo R.bridge_b_hi
  have bnd₂ := B.bridge hs hst ht R.corner_a R.corner_b R.corner_c_lo R.corner_c_hi
    R.bridge_a (by simpa only [abs_of_nonneg bb0] using R.bridge_b_hi : |co.bb| ≤ C₀*s) R.bridge_c_lo R.bridge_c_hi
  have lowW : 4*c^2*w ≤ W := by
    have raw0 := hc.trans_le hcRaw
    have sq := mul_le_mul hcRaw hcRaw hc.le raw0.le
    have sw : 4*c^2*w ≤ 4*(11*J/12*min r (1/C₀))^2*w := by
      nlinarith only [mul_le_mul_of_nonneg_right sq wpos.le]
    exact le_min (sw.trans bnd₁.1) (sw.trans bnd₂.1)
  have hposW : 0 < W := (show 0 < 4*c^2*w by positivity).trans_le lowW
  have hwb : 0 < wB := hposW.trans_le (min_le_left ..)
  have hwc : 0 < wC := hposW.trans_le (min_le_right ..)
  have upW : W ≤ H*w := (min_le_left wB wC).trans bnd₁.2
  have babs (v) (q : C v) : |(g v).b q| ≤ C₀*t := by
    rw [abs_of_nonneg ((div_pos (hs.trans_le hst) hC).le.trans (layout.b_lower v q))]
    exact layout.b_upper v q
  have bf := B.field (g v₀) (d v₀) (layout.noFix _ _) (hs.trans_le hst) ht
    (layout.a_range _ _) (babs _ _) (layout.c_range _ _)
  have wnear : w ≤ near := by
    have sq : (1:ℝ) ≤ (m:ℝ)^2 := by nlinarith [mul_le_mul hm' hm' zero_le_one (by positivity : 0 ≤ (m:ℝ))]
    exact wA.trans ((by nlinarith only [mul_le_mul_of_nonneg_right sq hA.le] : A ≤ (m:ℝ)^2*A).trans
      (hsmall.trans (min_le_right ..)))
  have mon := mul_le_mul_of_nonneg_left upW (by norm_num : (0:ℝ) ≤ 13/5)
  have smallM : 13/5*W < 11*J/6*r := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*B₀)).mp wnear
    change w*(2*(13/5*H)) ≤ _ at h
    nlinarith only [mon,h,mul_pos hJ hr]
  have sizeLam := CandidateScales.field_size hJ hr.le hlam wpos.le bf.1
    (fun x hx hx' => (bf.2.2.2.1 x hx hx').1) hhi smallM upW
  have ltA := CandidateScales.field_below_cycle hJ hJG hcJ hD hA sizeLam sep hc₁
  have smallDA : 4*D*A ≤ 1 := by
    have hma := mul_le_mul_of_nonneg_right hm' hA.le
    nlinarith only [sm.cycle, mul_le_mul_of_nonneg_left hma hD.le, mul_nonneg hD.le hA.le]
  have absLam : |lam| ≤ A := (abs_of_nonneg hlam).le.trans ltA.le
  have P := layout.parameters μ lam hsym hLip hD1 hG.le hGD
    (show G*C₀ ≤ D by rw [mul_comm]; exact le_max_right ..) (hs.le.trans hst) hs.le hC absLam smallDA

  let κ (v : V) (q : C v) := CycleCoefficient.kappa μ ((g v).a ((g v).predecessor q))
    ((g v).a q) ((g v).b q) ((g v).c q)
  have kb (v : V) (q : C v) : c/2*A ≤ κ v q ∧ |κ v q| ≤ 2*D*A := by
    have k := B.cycle (hs.trans_le hst) ht (layout.a_range v ((g v).predecessor q)) (layout.a_range v q)
      (layout.b_lower v q) (layout.b_upper v q) (layout.c_range v q)
    have h := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcRaw (by norm_num : (0:ℝ)≤2)) hA.le).trans k.1
    have pos : 0 ≤ κ v q := (by positivity : 0 ≤ c/2*A).trans h
    exact ⟨h, (abs_of_nonneg pos).le.trans k.2⟩
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ 7/5*W).trans hlo
  have hM : |M| ≤ B₀*w := by
    rw [abs_of_nonneg hM0]
    exact hhi.trans (by dsimp [B₀]; linarith only [mon])
  have absL : |lam| ≤ L*w := (abs_of_nonneg hlam).le.trans sizeLam
  have marg := BlockMarginals.from_cycles μ g d lam h P m hm hm1 layout.inj layout.noFix
    (fun v q => (kb v q).2) (layout.bias_eq μ lam) hD.le hL hB₀.le hM absL absLam sm.cycle sm.product
  have nv (v : V) : (Fintype.card (C v):ℝ) ≤ m := by
    have hcard : Fintype.card (C v) ≤ Fintype.card (Sigma C) :=
      Fintype.card_le_of_injective (Sigma.mk v) (fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2)
    exact_mod_cast hcard.trans hm
  have mixed := BlockSmallness.bridge_field_budget hJ hJG hD hA.le wpos.le sep hc₁ bnd₁.2 bnd₂.2 absL
  have δpos : 0 < dν*A*A' := by positivity
  have hrelative : 2*(dν*A*A') ≤ c^2*w := by
    have h := mul_le_mul_of_nonneg_right hdκ (mul_nonneg hA.le hA'.le)
    have j := mul_le_mul_of_nonneg_left (B.truncation (hs.le.trans hst) hs.le).1 (sq_nonneg c)
    nlinarith only [h,j]
  have hweak : c^2*w ≤ c*A := by
    have z := mul_le_mul_of_nonneg_left wA hc.le
    have z' := mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) (show 0 ≤ c*w by positivity)
    nlinarith only [z,z']
  have hbudget : 2*(Kp+Rb)*(m:ℝ)^2*A*w ≤ 2/5*W := sm.constant lowW

  apply BlockModes.gap μ graph g d (-lam) h layout.graph hc.le (layout.homogeneous lam) P m hm hi hst sm.size
    layout.cycle layout.inj layout.noFix (M := M)
    (baseline := ∏ v, FieldLaw.normalized μ (fieldCycles g d (-lam) v) (fun _ => false))
    (R := Kp*(m:ℝ)^2*A*w) δpos hwb hwc hlo hhi (fun v q => (kb v q).1)
  · intro v
    have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nv v) (by positivity : 0 ≤ 12*D)) hA.le).trans sm.cycle
    have hex := BlockFactors.exp_error (by positivity : 0 ≤ 12*D*(Fintype.card (C v):ℝ)*A) (h.trans (by norm_num))
    linarith only [h, hex]
  · exact marg.1
  · exact marg.2
  · simpa only [abs_neg] using mixed
  · intro v; exact sm.mixed (Nat.cast_nonneg _) (nv v)
  · exact hrelative.trans hweak
  · change 2*(dν*A*A') ≤ 4*W/5-2*(Kp*(m:ℝ)^2*A*w+Rb*(m:ℝ)^2*A*w)
    linarith only [hrelative,lowW,hbudget,hposW]
  · exact sm.cap (Nat.cast_nonneg _) (by exact_mod_cast hi) bnd₁.2 bnd₂.2

end MostLikelyDelaunay.ScalarBlock
