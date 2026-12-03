-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.BlockModes
import MostLikelyDelaunay.CandidateList
import MostLikelyDelaunay.ScalarLayout
import MostLikelyDelaunay.PaperConstants
import MostLikelyDelaunay.ScalarBlock

open MeasureTheory
open scoped ENNReal

namespace MostLikelyDelaunay.CandidateDecoding

open BlockModes CellTests BlockLaw NonconstantBlock DyadicScales CandidateScales FieldGrid FieldResponse

variable {V E : Type*} {C : V → Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]

def Certified (μ : Measure ℝ) [IsProbabilityMeasure μ] (G : SimpleGraph V) (g : ∀ v, LinearCycle (C v))
    (d : ∀ v, C v) (h : Bridges (Sigma C) E) (lam β : ℝ) : Prop :=
  let F := fieldCycles g d (-lam)
  ∀ mode, (∀ s, mass μ F h s ≤ mass μ F h mode) → LinearDecoding.correct G d mode ∧
    ∀ s, ¬ LinearDecoding.correct G d s →
      mass μ F h s ≤ mass μ F h mode - 2*β/2^Fintype.card (Sigma C ⊕ E) ∧
      mass μ F h s ≤ (1-β)*mass μ F h mode

omit [DecidableEq V] in
theorem weaken (μ : Measure ℝ) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (g : ∀ v, LinearCycle (C v)) (d : ∀ v, C v) (h : Bridges (Sigma C) E)
    {lam β δ : ℝ} (hle : β ≤ δ) (cert : Certified μ G g d h lam δ) :
    Certified μ G g d h lam β := by
  let F := fieldCycles g d (-lam)
  intro mode best
  obtain ⟨good, gap⟩ := cert mode best
  refine ⟨good,?_⟩
  intro s bad
  obtain ⟨absGap,relGap⟩ := gap s bad
  change mass μ F h s ≤ mass μ F h mode - 2*δ/2^Fintype.card (Sigma C ⊕ E) at absGap
  change mass μ F h s ≤ (1-δ)*mass μ F h mode at relGap
  have h : 2*β/(2:ℝ)^Fintype.card (Sigma C ⊕ E) ≤ 2*δ/2^Fintype.card (Sigma C ⊕ E) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨absGap.trans (sub_le_sub_left h _), relGap.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hle _) measureReal_nonneg)⟩

def Listed (μ : Measure ℝ) [IsProbabilityMeasure μ] (C₀ β : ℝ) (m cap j k : ℕ) : Prop :=
  ∀ {U B : Type} {F : U → Type} [Fintype U] [DecidableEq U] [Fintype B]
    [∀ u, Fintype (F u)] [∀ u, DecidableEq (F u)]
    (G : SimpleGraph U) (g : ∀ u, LinearCycle (F u)) (d : ∀ u, F u) (h : Bridges (Sigma F) B)
    (u₀ : U) (v : Coefficients), ScalarLayout.Layout G g d h u₀ v C₀ (scale j) (scale k) →
    Fintype.card (Sigma F) ≤ m → Fintype.card B ≤ m →
    ∃ i, (j,k,i) ∈ CandidateList.indices cap ∧ Certified μ G g d h (field (dyadicStart (2*j+k)) i) β

theorem from_crossing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C₀ J G₀ a c d₀ cν : ℝ} (hC : 0 < C₀) {cap j k : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d₀) (hJ : 0 < J) (hJG : J ≤ G₀)
    (hν : cν ≤ J/2) (hcmax : c ≤ cν*J/(250*G₀*(max 1 (C₀*G₀))^2))
    (P : CrossingPair μ a c cap j k) (fields : HasField μ C₀ J G₀ j k)
    {U B : Type} {F : U → Type} [Fintype U] [DecidableEq U] [Fintype B]
    [∀ u, Fintype (F u)] [∀ u, DecidableEq (F u)]
    (G : SimpleGraph U) (g : ∀ u, LinearCycle (F u)) (d : ∀ u, F u) (h : Bridges (Sigma F) B)
    (u₀ : U) (v : Coefficients) (L : ScalarLayout.Layout G g d h u₀ v C₀ (scale j) (scale k))
    (decode : ∀ lam : ℝ, 0 ≤ lam → 7/5*CandidateScales.interaction μ v ≤ bias μ (g u₀) (d u₀) lam →
      bias μ (g u₀) (d u₀) lam ≤ 13/5*CandidateScales.interaction μ v →
      |lam| ≤ (6*(max 1 (C₀*G₀))^2/J)*Truncation.joint μ (scale j) (scale k) →
      |lam| < Truncation.mean μ (scale j) → Certified μ G g d h lam
        (d₀*Truncation.mean μ (scale j)*Truncation.mean μ (scale k))) :
    ∃ i, (j,k,i) ∈ CandidateList.indices cap ∧
      Certified μ G g d h (field (dyadicStart (2*j+k)) i) (d₀*c*a^2/8) := by
  have b0 := (div_pos (scale_pos j) hC).le.trans (L.b_lower u₀ (d u₀))
  have hb := L.b_upper u₀ (d u₀)
  obtain ⟨i,hi,hlo,hhi,size,small⟩ := CandidateList.calibrated_entry μ ha hc hJ hJG hν hcmax
    P fields v L.range (g u₀) (d u₀) (L.noFix u₀ (d u₀)) (L.a_range u₀ (d u₀))
    ((abs_of_nonneg b0).le.trans hb) (L.c_range u₀ (d u₀))
  let lam : ℝ := field (dyadicStart (2*j+k)) i
  have hpos : 0 ≤ lam := by dsimp [lam,field,dyadicStart]; positivity
  have hweight : 0 ≤ CandidateScales.interaction μ v := by linarith only [hlo,hhi]
  have certified := decode lam hpos hlo (hhi.le.trans (by linarith only [hweight])) size small
  refine ⟨i,hi,weaken μ G g d h ?_ certified⟩
  have diff := mul_le_mul_of_nonneg_left (product_margin μ ha hc P).1.le hd.le
  linarith only [diff]

def PolynomialFamily (μ : Measure ℝ) [IsProbabilityMeasure μ] (C₀ γ : ℝ) : Prop :=
    ∃ (γ' c d : ℚ) (K A : ℕ), 0 < γ' ∧ (γ' : ℝ) ≤ γ ∧ 0 < c ∧ 0 < d ∧ 3 ≤ K ∧ 0 < A ∧
      ∀ m : ℕ, 1 ≤ m →
        let ℓ := Nat.clog 2 (m+1)
        let a := scale (K*ℓ)
        let cap := TailScales.cutoff A γ' (c*a/2)
        (CandidateList.indices cap).card ≤ 13*(cap+1)^3 ∧
        (cap:ℝ) ≤ 4 + (2*(A:ℝ)/c)^(γ':ℝ)⁻¹ * (2*((m:ℝ)+1))^((K:ℝ)/γ') ∧
        ∃ j k, CrossingPair μ a c cap j k ∧ Listed μ C₀ ((d:ℝ)*c*a^2/8) m cap j k

theorem of_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ} {G C₀ L γ : ℝ}
    (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hcap : ∀ x, f x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hC : 2 ≤ C₀)
    (hL : 0 ≤ L) (hγ : 0 < γ)
    (tail : ∀ s : ℕ, 1 ≤ s → μ.real {x | (2:ℝ)^s < |x|} ≤ L/(s:ℝ)^γ) :
    PolynomialFamily μ C₀ γ := by
  obtain ⟨γ',hγ'₀,hγ'₁⟩ := exists_rat_btwn hγ
  have tail' (s : ℕ) (hs : 1 ≤ s) : μ.real {x | (2:ℝ)^s < |x|} ≤ L/(s:ℝ)^(γ':ℝ) := by
    have hsR : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    have hpow := Real.rpow_le_rpow_of_exponent_le hsR hγ'₁.le
    exact (tail s hs).trans (div_le_div_of_nonneg_left hL (Real.rpow_pos_of_pos (by linarith) _) hpow)
  let J := ∫ x, f x ∂μ
  have norm := DensityNormalization.square_normalization μ f hm h0 hcap hlaw
  have hJ : 0 < J := norm.2.1
  have hJG : J ≤ G := norm.2.2
  let _ : NullSingletonClass μ := by
    rw [hlaw]; exact ⟨fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  have lip := Truncation.cdf_lipschitz_of_domination μ (hJ.le.trans hJG)
    (DensityNormalization.domination μ f hlaw hcap)
  obtain ⟨r,t₁,hr,_,ht₁,_,bounds,rawpos,half,overJ⟩ := PaperConstants.from_density μ hm h0 hcap hlaw hsym hC
  let cν := ScalarBlock.low C₀ J r
  have hcν : 0 < cν := by dsimp only [cν,ScalarBlock.low]; exact lt_min (by norm_num) (lt_min (half_pos hJ) rawpos)
  have cνJ : cν ≤ J/2 := (min_le_right ..).trans (min_le_left ..)
  obtain ⟨c,d,hc,hc1,hcb,hd,hdb⟩ := PaperConstants.rational_choices hJ (hJ.trans_le hJG)
    (lt_max_of_lt_left (by norm_num : (0:ℝ)<1) : 0 < max 1 (C₀*G)) hcν
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨η,hη,decoder⟩ := ScalarBlock.gap μ bounds hsym lip hJ hJG hr hC
  have hCpos : 0 < C₀ := by linarith
  obtain ⟨K,A,hK,hA,search⟩ := candidates_of_tail μ hm h0 hcap hlaw hsym hCpos hη ht₁ hL hγ'₀ tail'
  refine ⟨γ',c,d,K,A,by exact_mod_cast hγ'₀,hγ'₁.le,hc,hd,hK,hA,?_⟩
  intro m hm1 ℓ a cap
  have hℓ : 1 ≤ ℓ := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simp; omega)
  have hmℓ : (m:ℝ) ≤ 2^ℓ := by
    exact_mod_cast (Nat.le_succ m).trans (Nat.le_pow_clog (by decide : 1<2) (m+1))
  obtain ⟨j,k,P,ht,small,sep,gain,fields⟩ := search ℓ m hℓ hmℓ hcR hc1
  refine ⟨CandidateList.count cap, TailScales.polynomial_cutoff A K m hγ'₀ hcR,j,k,P,?_⟩
  intro U B F _ _ _ _ _ graph g des h v₀ coeff layout hcells hedges
  refine from_crossing μ hCpos (scale_pos _) hcR hdR hJ hJG cνJ hcb P fields
    graph g des h v₀ coeff layout ?_
  intro lam hlam hlo hhi _ _
  exact decoder graph g des h v₀ coeff layout m hm1 hcells hedges (scale_pos _) (scale_antitone P.order)
    ht.le hcb hdR hdb sep.le small.le hlam hlo hhi

theorem of_tail_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ → ENNReal)
    (hw : AEMeasurable w volume) {G C₀ L γ : ℝ} (hG : 0 ≤ G)
    (hcap : ∀ᵐ x ∂(volume : Measure ℝ), w x ≤ ENNReal.ofReal G)
    (hlaw : μ = volume.withDensity w) (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (hC : 2 ≤ C₀) (hL : 0 ≤ L) (hγ : 0 < γ)
    (tail : ∀ s : ℕ, 1 ≤ s → μ.real {x | (2:ℝ)^s < |x|} ≤ L/(s:ℝ)^γ) :
    PolynomialFamily μ C₀ γ := by
  obtain ⟨g, gm, hg, _, rep⟩ := DensityNormalization.bounded_representative w hw hG hcap
  exact of_tail μ gm (fun x => (hg x).1) (fun x => (hg x).2) (hlaw.trans rep)
    hsym hC hL hγ tail

omit [DecidableEq V] in

theorem exists_correct_mode (μ : Measure ℝ) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (g : ∀ v, LinearCycle (C v)) (d : ∀ v, C v) (h : Bridges (Sigma C) E)
    {lam β : ℝ} (cert : Certified μ G g d h lam β) :
    ∃ mode, (∀ s, mass μ (fieldCycles g d (-lam)) h s ≤ mass μ (fieldCycles g d (-lam)) h mode) ∧
      LinearDecoding.correct G d mode := by
  classical
  let p := mass μ (fieldCycles g d (-lam)) h
  obtain ⟨mode,_,hm⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have best (s) : p s ≤ p mode := hm s (Finset.mem_univ s)
  exact ⟨mode,best,(cert mode best).1⟩

end MostLikelyDelaunay.CandidateDecoding
