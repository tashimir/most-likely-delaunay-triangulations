-- Supports "Decoding a maximum independent set from optimal cycle phases" in the paper.
import MostLikelyDelaunay.DyadicScales
import MostLikelyDelaunay.TailScales
import MostLikelyDelaunay.ScalarWeights
import MostLikelyDelaunay.FieldCandidates

open MeasureTheory Filter
open scoped Topology ENNReal

namespace MostLikelyDelaunay.CandidateScales

open Truncation DyadicScales FieldGrid FieldResponse CellTests

theorem uniform_exponent {limit budget : ℝ} (hl : 0 < limit) (hb : 0 < budget) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → scale (K*ℓ) < limit ∧
      ∀ m : ℕ, (m : ℝ) ≤ 2^ℓ → (m:ℝ)^2 * scale (K*ℓ) < budget := by
  have hs : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (hs.eventually_lt_const (lt_min hl hb)).exists
  let K := n+3
  have hnK : n ≤ K := by dsimp [K]; omega
  refine ⟨K,by dsimp [K]; omega,?_⟩
  intro ℓ hℓ
  have hnℓ : n ≤ K*ℓ := hnK.trans (by simpa using Nat.mul_le_mul_left K hℓ)
  refine ⟨(scale_antitone hnℓ).trans_lt (hn.trans_le (min_le_left ..)),?_⟩
  intro m hm
  have scaleK : 4*scale K ≤ scale n := by
    dsimp [K,scale]; rw [pow_add]; norm_num
    linarith [scale_pos n, show (0:ℝ) ≤ (1/2)^n by positivity]
  calc
    (m:ℝ)^2 * scale (K*ℓ) ≤ ((2:ℝ)^ℓ)^2 * scale (K*ℓ) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (m:ℝ)) hm]) (scale_pos _).le
    _ = (4*scale K)^ℓ := by
      unfold scale; rw [pow_mul, mul_pow, show (4:ℝ)=2^2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [pow_mul]
    _ ≤ (scale n)^ℓ := pow_le_pow_left₀ (by positivity [scale_pos K]) scaleK _
    _ ≤ (scale n)^1 := pow_le_pow_of_le_one (scale_pos n).le (scale_le_one n) hℓ
    _ < budget := by simpa using hn.trans_le (min_le_right ..)

structure Coefficients where
  ca : ℝ
  cb : ℝ
  cc : ℝ
  ba : ℝ
  bb : ℝ
  bc : ℝ

structure InRange (v : Coefficients) (C₀ t s : ℝ) : Prop where
  corner_a : |v.ca-1| ≤ C₀*t
  corner_b : |v.cb| ≤ C₀*t
  corner_c_lo : t/C₀ ≤ v.cc
  corner_c_hi : v.cc ≤ C₀*t
  bridge_a : |v.ba-1| ≤ C₀*s
  bridge_b_lo : s/C₀ ≤ v.bb
  bridge_b_hi : v.bb ≤ C₀*s
  bridge_c_lo : s/C₀ ≤ v.bc
  bridge_c_hi : v.bc ≤ C₀*s

noncomputable def interaction (μ : Measure ℝ) (v : Coefficients) : ℝ :=
  min (BridgeWeights.weight μ v.ca v.cb v.cc v.ba (-v.bc) v.bb)
      (BridgeWeights.weight μ v.ca v.cb v.cc v.ba v.bb v.bc)

theorem interaction_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {C₀ J r G t₁ t s : ℝ}
    (B : UniformWeights.Bounds μ C₀ J r G t₁) (v : Coefficients)
    (hc : 0 < C₀) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ t₁) (R : InRange v C₀ t s) :
    4*(11*J/12*min r (1/C₀))^2 * joint μ t s ≤ interaction μ v ∧
    interaction μ v ≤ 4*(max 1 (C₀*G))^2 * joint μ t s := by
  have hbp : 0 ≤ v.bb := (div_pos hs hc).le.trans R.bridge_b_lo
  have hcp : 0 ≤ v.bc := (div_pos hs hc).le.trans R.bridge_c_lo
  have Hc : abs (-v.bc) ≤ C₀*s := by simpa only [abs_neg, abs_of_nonneg hcp] using R.bridge_c_hi
  have Hb : |v.bb| ≤ C₀*s := by simpa only [abs_of_nonneg hbp] using R.bridge_b_hi
  have left := B.bridge hs hst ht R.corner_a R.corner_b R.corner_c_lo R.corner_c_hi
    R.bridge_a Hc
    R.bridge_b_lo R.bridge_b_hi
  have right := B.bridge hs hst ht R.corner_a R.corner_b R.corner_c_lo R.corner_c_hi
    R.bridge_a Hb
    R.bridge_c_lo R.bridge_c_hi
  exact ⟨le_min left.1 right.1, (min_le_left ..).trans left.2⟩

theorem field_start (j k : ℕ) : (dyadicStart (2*j+k) : ℝ) = scale j ^ 2 * scale k := by
  simp [dyadicStart, scale, pow_add, pow_mul, Nat.mul_comm 2 j]

theorem field_size {M : ℝ → ℝ} {J r θ W Cν w : ℝ}
    (hJ : 0 < J) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hw : 0 ≤ w) (mono : Monotone M)
    (lower : ∀ x, 0 ≤ x → x ≤ r → 11*J/6*x ≤ M x)
    (upper : M θ ≤ 13/5*W) (small : 13/5*W < 11*J/6*r)
    (weight : W ≤ 4*Cν^2*w) : θ ≤ (6*Cν^2/J)*w := by
  have θr : θ < r := lt_of_not_ge fun h => (not_lt_of_ge (mono h))
    (upper.trans_lt (small.trans_le (lower r hr le_rfl)))
  have localSlope := lower θ hθ θr.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hJ]
  nlinarith only [localSlope,upper,weight,mul_nonneg (sq_nonneg Cν) hw]

theorem field_below_cycle {θ w A c cν Cν J G : ℝ}
    (hJ : 0 < J) (hJG : J ≤ G) (hcν : cν ≤ J/2) (hC : 0 < Cν) (hA : 0 < A)
    (hθ : θ ≤ (6*Cν^2/J)*w) (sep : w ≤ c*A)
    (hc : c ≤ cν*J/(250*G*Cν^2)) : θ < A := by
  have hG := hJ.trans_le hJG
  have cBound := (le_div_iff₀ (by positivity)).mp hc
  have cAux : 250*G*(c*Cν^2) ≤ G*(J/2) := by
    nlinarith only [cBound,mul_le_mul_of_nonneg_right hcν hJ.le,
      mul_le_mul_of_nonneg_right hJG (by linarith : 0 ≤ J/2)]
  have hprod : 250*(c*Cν^2) ≤ J/2 := by
    apply le_of_mul_le_mul_left (a := G) _ hG
    nlinarith only [cAux]
  have coeff : (6*Cν^2/J)*c < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hJ]
    nlinarith only [hprod,hJ]
  calc
    θ ≤ (6*Cν^2/J)*w := hθ
    _ ≤ (6*Cν^2/J)*(c*A) := mul_le_mul_of_nonneg_left sep (by positivity)
    _ = ((6*Cν^2/J)*c)*A := (mul_assoc _ _ _).symm
    _ < A := by simpa only [one_mul] using mul_lt_mul_of_pos_right coeff hA

def HasField (μ : Measure ℝ) [IsProbabilityMeasure μ] (C₀ J G : ℝ) (j k : ℕ) : Prop :=
  ∀ v : Coefficients, InRange v C₀ (scale j) (scale k) →
    ∀ {ι : Type} [Fintype ι] (g : LinearCycle ι) (d : ι), g.predecessor d ≠ d →
    |g.a d-1| ≤ C₀*scale j → |g.b d| ≤ C₀*scale j → |g.c d| ≤ C₀*scale j →
    ∃ i ≤ 4*(2*j+k), 0 < i ∧ field (dyadicStart (2*j+k)) i < 5/16 ∧
      7/5*interaction μ v ≤ bias μ g d (field (dyadicStart (2*j+k)) i) ∧
      bias μ g d (field (dyadicStart (2*j+k)) i) < 21/10*interaction μ v ∧
      (field (dyadicStart (2*j+k)) i : ℝ) ≤ (6*(max 1 (C₀*G))^2/J)*joint μ (scale j) (scale k) ∧
      ∀ n < i, field (dyadicStart (2*j+k)) n < 1/4

theorem finite_candidates (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {G C₀ budget target : ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hcap : ∀ x, f x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hC : 0 < C₀) (he : 0 < budget) (hTarget : 0 < target) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ ℓ m : ℕ, 1 ≤ ℓ → (m:ℝ) ≤ 2^ℓ →
      ∀ {c : ℝ}, 0 < c → c ≤ 1 → ∀ J : ℕ,
      mean μ (scale J) ≤ c*scale (K*ℓ)/2 →
      ∃ j k, CrossingPair μ (scale (K*ℓ)) c J j k ∧ scale j < target ∧
        (m:ℝ)^2 * mean μ (scale j) < budget ∧ HasField μ C₀ (∫ x, f x ∂μ) G j k := by
  let _ : NullSingletonClass μ := by
    rw [hlaw]
    exact ⟨fun x => withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  let a₀ := mean μ 1
  have h₀ : 0 < a₀ := mean_one_pos μ
  let D := ∫ x, f x ∂μ
  have normD := DensityNormalization.square_normalization μ f hm h0 hcap hlaw
  have hD : 0 < D := normD.2.1
  have hG : 0 ≤ G := (h0 0).trans (hcap _)
  obtain ⟨r,hr,_,tbd⟩ := UniformDensity.uniform_window μ hm h0 hcap hlaw
  obtain ⟨rf,hrf,_,cal⟩ := FieldCandidates.calibrated_of_density μ hsym hm h0 hcap hlaw
  have dom := DensityNormalization.domination μ f hlaw hcap
  have lip : LipschitzWith ⟨G,hG⟩ (LocalMeans.cdf μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, Real.dist_eq]
    exact cdf_lipschitz_of_domination μ hG dom u v
  obtain ⟨t₁,ht₁,_,B⟩ := UniformWeights.of_windows μ hsym lip.continuous hC hr tbd
  let L := 4*(11*D/12*min r (1/C₀))^2
  let H := 4*(max 1 (C₀*G))^2
  have hL : 0 < L := by
    have : 0 < min r (1/C₀) := lt_min hr (by positivity)
    dsimp [L]; positivity
  have hH : 0 < H := by
    have : 0 < max 1 (C₀*G) := lt_max_of_lt_left zero_lt_one
    dsimp [H]; positivity
  let level := 11*D/6 * min (min (4*rf/5) (1/4)) r
  have hlevel : 0 < level := by unfold level; exact mul_pos (by positivity) (lt_min (lt_min (by positivity) (by norm_num)) hr)
  let small := min t₁ (min (rf/C₀) (L*a₀^2/(2*G+1)))
  have hsmall : 0 < small := lt_min ht₁ (lt_min (div_pos hrf hC)
    (div_pos (by positivity) (by positivity)))
  let limit := min (a₀/4) (min (a₀*small) (level/(3*H+1)))
  have hlim : 0 < limit := lt_min (by positivity) (lt_min (mul_pos h₀ hsmall) (by positivity))
  obtain ⟨K,hK,expo⟩ := uniform_exponent (lt_min hlim (mul_pos h₀ hTarget)) he
  refine ⟨K,hK,?_⟩
  intro ℓ m hℓ hmSize c hc hc1 J hE
  let a := scale (K*ℓ)
  have ha : 0 < a := scale_pos _
  obtain ⟨haBoth,hBudget⟩ := expo ℓ hℓ
  have haLim := haBoth.trans_le (min_le_left ..)
  obtain ⟨j,k,P⟩ := exists_crossing_pair μ ha hc hc1 (haLim.trans_le (min_le_left ..)) hE
  have htarget : scale j < target := lt_of_mul_lt_mul_left
    (((mean_lower μ (scale_pos j).le (scale_le_one j)).trans P.cycle_upper).trans_lt
      (haBoth.trans_le (min_le_right ..))) h₀.le
  refine ⟨j,k,P,htarget,(mul_le_mul_of_nonneg_left P.cycle_upper (sq_nonneg _)).trans_lt (hBudget m hmSize),?_⟩
  let t := scale j
  let s := scale k
  have ht : 0 < t := scale_pos _
  have hs : 0 < s := scale_pos _
  have hst : s ≤ t := scale_antitone P.order
  have hta : a₀*t ≤ a := (mean_lower μ ht.le (scale_le_one j)).trans P.cycle_upper
  have haA : a < a₀*small := haLim.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hts : t < small := lt_of_mul_lt_mul_left (hta.trans_lt haA) h₀.le
  have ht₁' := hts.le.trans (min_le_left ..)
  have htr : C₀*t ≤ rf := by
    have h := hts.le.trans ((min_le_right ..).trans (min_le_left ..))
    simpa only [mul_comm t C₀] using (le_div_iff₀ hC).mp h
  have htG : 2*G*t < L*a₀^2 := by
    have h := hts.trans_le ((min_le_right ..).trans (min_le_right ..))
    have h' := (lt_div_iff₀ (by positivity : 0 < 2*G+1)).mp h
    linarith
  intro v R ι _ g d hne hga hgb hgc
  obtain ⟨low,high⟩ := interaction_bounds μ B v hC hs hst ht₁' R
  change L*joint μ t s ≤ interaction μ v at low
  change interaction μ v ≤ H*joint μ t s at high
  have lower : L*(a₀*t)*(a₀*s) ≤ interaction μ v := by
    have pair := mul_le_mul (mean_lower μ ht.le (scale_le_one j))
      (mean_lower μ hs.le (scale_le_one k)) (mul_nonneg h₀.le hs.le) (mean_nonneg μ ht.le)
    calc
      _ = L*((a₀*t)*(a₀*s)) := by ring
      _ ≤ L*joint μ t s := mul_le_mul_of_nonneg_left (pair.trans (means_le_joint μ ht.le hs.le)) hL.le
      _ ≤ _ := low
  have hw : 0 < interaction μ v := lt_of_lt_of_le (by positivity) lower
  have base : 2*G*(dyadicStart (2*j+k):ℝ) < 7/5*interaction μ v := by
    rw [field_start]
    change 2*G*(t^2*s) < _
    have h := mul_lt_mul_of_pos_right htG (mul_pos ht hs)
    nlinarith only [h,lower,hw]
  have hac : a*(3*H+1) < level :=
    (lt_div_iff₀ (by positivity)).mp (haLim.trans_le ((min_le_right ..).trans (min_le_right ..)))
  have cycleBound : mean μ s ≤ a := P.bridge_upper.trans (by nlinarith [mul_le_mul_of_nonneg_right hc1 ha.le])
  have upper := high.trans (mul_le_mul_of_nonneg_left ((joint_le_mean_right μ ht.le hs.le).trans cycleBound) hH.le)
  have strong : 13/5*interaction μ v < level := by nlinarith only [upper,hac,ha,mul_pos hH ha]
  have endpt : 7/5*interaction μ v ≤ 11*D/6 * min (4*rf/5) (1/4) :=
    ((show 7/5*interaction μ v ≤ 13/5*interaction μ v by linarith).trans strong.le).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity))
  obtain ⟨i,hi,hpos,hval,hprior,hlo,hup,_⟩ := cal g d hne (hga.trans htr) (hgb.trans htr)
    (hgc.trans htr) (2*j+k) (by have := P.lower_index; omega) _ hw base endpt
  have smallW := strong.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity : 0 ≤ 11*D/6))
  obtain ⟨mono,_,_,near,_⟩ := B.field g d hne ht ht₁' hga hgb hgc
  have hField : (0 : ℝ) ≤ field (dyadicStart (2*j+k)) i := by unfold field dyadicStart; positivity
  have size := field_size hD hr.le hField (joint_nonneg μ ht.le hs.le) mono
    (fun x hx hh => (near x hx hh).1) (hup.le.trans (by linarith)) smallW high
  exact ⟨i,hi,hpos,hval,hlo,hup,size,fun n hn => (hprior n hn).1⟩

theorem candidates_of_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {G C₀ budget target C γ : ℝ} (hm : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hcap : ∀ x, f x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hC : 0 < C₀) (he : 0 < budget)
    (hTarget : 0 < target) (hCtail : 0 ≤ C) (hγ : 0 < γ)
    (tail : ∀ s : ℕ, 1 ≤ s → μ.real {x | (2:ℝ)^s < |x|} ≤ C / (s:ℝ)^γ) :
    ∃ K A : ℕ, 3 ≤ K ∧ 0 < A ∧ ∀ ℓ m : ℕ, 1 ≤ ℓ → (m:ℝ) ≤ 2^ℓ →
      ∀ {c : ℝ}, 0 < c → c ≤ 1 →
      let a := scale (K*ℓ)
      let cap := TailScales.cutoff A γ (c*a/2)
      ∃ j k, CrossingPair μ a c cap j k ∧ scale j < target ∧ (m:ℝ)^2 * mean μ (scale j) < budget ∧
        joint μ (scale j) (scale k) < c*mean μ (scale j) ∧
        c*a^2/8 < mean μ (scale j)*mean μ (scale k) ∧ HasField μ C₀ (∫ x, f x ∂μ) G j k := by
  obtain ⟨A,hA,upper⟩ := TailScales.dyadic_upper μ hCtail hγ tail
  obtain ⟨K,hK,existsPair⟩ := finite_candidates μ hm h0 hcap hlaw hsym hC he hTarget
  refine ⟨K,A,hK,hA,?_⟩
  intro ℓ m hℓ hm' c hc hc1
  dsimp only
  let a := scale (K*ℓ)
  have ha : 0 < a := scale_pos _
  have spec := TailScales.cutoff_spec A hγ (by positivity : 0 < c*a/2)
  obtain ⟨j,k,P,ht,small,field⟩ := existsPair ℓ m hℓ hm' hc hc1 _ ((upper _ spec.1).trans spec.2)
  exact ⟨j,k,P,ht,small,separation μ hc P,(product_margin μ ha hc P).1,field⟩

end MostLikelyDelaunay.CandidateScales
