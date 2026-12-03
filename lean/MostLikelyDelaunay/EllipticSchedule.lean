-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticField
import MostLikelyDelaunay.CandidateScales

namespace MostLikelyDelaunay.EllipticSchedule
open MeasureTheory Truncation DyadicScales FieldGrid FieldResponse CellTests CandidateScales
open scoped Topology ENNReal

def ScaledField (S : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (C₀ J G : ℝ) (j k : ℕ) : Prop :=
  ∀ v : Coefficients, InRange v C₀ (scale j) (scale k) →
    ∀ {ι : Type} [Fintype ι] (g : LinearCycle ι) (d : ι), g.predecessor d ≠ d →
    |g.a d-1| ≤ C₀*scale j → |g.b d| ≤ C₀*scale j → |g.c d| ≤ C₀*scale j →
    ∃ i ≤ 4*(2*j+k), 0 < i ∧ field (dyadicStart (2*j+k)) i < 5/16 ∧
      7/5*interaction μ v ≤ bias μ g d ((field (dyadicStart (2*j+k)) i : ℝ)/S) ∧
      bias μ g d ((field (dyadicStart (2*j+k)) i : ℝ)/S) < 21/10*interaction μ v ∧
      (field (dyadicStart (2*j+k)) i : ℝ)/S ≤ (6*(max 1 (C₀*G))^2/J)*joint μ (scale j) (scale k) ∧
      ∀ n < i, field (dyadicStart (2*j+k)) n < 1/4

theorem finite_candidates (lo hi : ℝ) (lp : 0<lo) (lh : lo≤hi) (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {G C₀ budget target : ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hcap : ∀ x, f x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hC : 0 < C₀) (he : 0 < budget) (hTarget : 0 < target) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ ℓ m : ℕ, 1 ≤ ℓ → (m:ℝ) ≤ 2^ℓ →
      ∀ {c : ℝ}, 0 < c → c ≤ 1 → ∀ J : ℕ,
      mean μ (scale J) ≤ c*scale (K*ℓ)/2 →
      ∃ j k, CrossingPair μ (scale (K*ℓ)) c J j k ∧ scale j < target ∧
        (m:ℝ)^2 * mean μ (scale j) < budget ∧ ∀ S : ℝ, lo≤S → S≤hi → ScaledField S μ C₀ (∫ x, f x ∂μ) G j k := by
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
  let rf := r
  have hrf : 0<rf := hr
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
  have hip : 0<hi := lp.trans_le lh
  let level := 11*D/6 * min (min (4*rf/5) ((1/4)/hi)) r
  have hlevel : 0 < level := by unfold level; exact mul_pos (by positivity) (lt_min (lt_min (by positivity) (by positivity)) hr)
  let small := min t₁ (min (rf/C₀) (L*a₀^2*lo/(2*G+1)))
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
  intro S hlo hhi
  have sp : 0<S := lp.trans_le hlo
  have htG : 2*G*t < L*a₀^2*S := by
    apply lt_of_lt_of_le (b:=L*a₀^2*lo) _ (mul_le_mul_of_nonneg_left hlo (by positivity))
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
  have base : 2*G*((dyadicStart (2*j+k):ℝ)/S) < 7/5*interaction μ v := by
    rw [field_start]
    change 2*G*((t^2*s)/S) < _
    rw [←mul_div_assoc,div_lt_iff₀ sp]
    have h := mul_lt_mul_of_pos_right htG (mul_pos ht hs)
    nlinarith only [h,mul_le_mul_of_nonneg_right lower sp.le,mul_pos hw sp]
  have hac : a*(3*H+1) < level :=
    (lt_div_iff₀ (by positivity)).mp (haLim.trans_le ((min_le_right ..).trans (min_le_right ..)))
  have cycleBound : mean μ s ≤ a := P.bridge_upper.trans (by nlinarith [mul_le_mul_of_nonneg_right hc1 ha.le])
  have upper := high.trans (mul_le_mul_of_nonneg_left ((joint_le_mean_right μ ht.le hs.le).trans cycleBound) hH.le)
  have strong : 13/5*interaction μ v < level := by nlinarith only [upper,hac,ha,mul_pos hH ha]
  have endpt : 7/5*interaction μ v ≤ 11*D/6 * min (4*rf/5) ((1/4)/S) :=
    ((show 7/5*interaction μ v ≤ 13/5*interaction μ v by linarith).trans strong.le).trans
      (mul_le_mul_of_nonneg_left ((min_le_left ..).trans (min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) sp hhi))) (by positivity))
  obtain ⟨win⟩ := tbd (g.a d) (g.b d) (g.c d) (hga.trans htr) (hgb.trans htr) (hgc.trans htr)
  rw [← WeightInstances.zeroLaw_eq_affine μ g d hne] at win
  obtain ⟨i,hi,hpos,hval,hprior,hlo,hup,_⟩ := EllipticField.calibrated μ hsym g d win (2*j+k)
    (by have := P.lower_index; omega) sp hw base endpt
  have smallW := strong.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity : 0 ≤ 11*D/6))
  obtain ⟨mono,_,_,near,_⟩ := B.field g d hne ht ht₁' hga hgb hgc
  have hField : (0 : ℝ) ≤ (field (dyadicStart (2*j+k)) i:ℝ)/S := by unfold field dyadicStart; positivity
  have size := field_size hD hr.le hField (joint_nonneg μ ht.le hs.le) mono
    (fun x hx hh => (near x hx hh).1) (hup.le.trans (by linarith)) smallW high
  exact ⟨i,hi,hpos,hval,hlo,hup,size,fun n hn => (hprior n hn).1⟩

theorem candidates_of_tail (lo hi : ℝ) (lp : 0<lo) (lh : lo≤hi) (μ : Measure ℝ) [IsProbabilityMeasure μ]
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
        c*a^2/8 < mean μ (scale j)*mean μ (scale k) ∧ (∀ S : ℝ, lo≤S → S≤hi → ScaledField S μ C₀ (∫ x, f x ∂μ) G j k) := by
  obtain ⟨A,hA,upper⟩ := TailScales.dyadic_upper μ hCtail hγ tail
  obtain ⟨K,hK,existsPair⟩ := finite_candidates lo hi lp lh μ hm h0 hcap hlaw hsym hC he hTarget
  refine ⟨K,A,hK,hA,?_⟩
  intro ℓ m hℓ hm' c hc hc1
  dsimp only
  let a := scale (K*ℓ)
  have ha : 0 < a := scale_pos _
  have spec := TailScales.cutoff_spec A hγ (by positivity : 0 < c*a/2)
  obtain ⟨j,k,P,ht,small,field⟩ := existsPair ℓ m hℓ hm' hc hc1 _ ((upper _ spec.1).trans spec.2)
  exact ⟨j,k,P,ht,small,separation μ hc P,(product_margin μ ha hc P).1,field⟩

end MostLikelyDelaunay.EllipticSchedule
