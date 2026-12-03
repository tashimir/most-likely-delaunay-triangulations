-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticSchedule
import MostLikelyDelaunay.EllipticLayout
import MostLikelyDelaunay.CandidateDecoding

namespace MostLikelyDelaunay.EllipticCertificates
open MeasureTheory BlockModes CellTests BlockLaw NonconstantBlock DyadicScales CandidateScales
open FieldGrid FieldResponse CandidateDecoding
variable {V E : Type*} {C : V → Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]

def Listed (S : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (C₀ β : ℝ) (m cap j k : ℕ) : Prop :=
  ∀ {U B : Type} {F : U → Type} [Fintype U] [DecidableEq U] [Fintype B]
    [∀ u, Fintype (F u)] [∀ u, DecidableEq (F u)]
    (G : SimpleGraph U) (g : ∀ u, LinearCycle (F u)) (d : ∀ u, F u) (h : Bridges (Sigma F) B)
    (u₀ : U) (v : Coefficients), ScalarLayout.Layout G g d h u₀ v C₀ (scale j) (scale k) →
    Fintype.card (Sigma F) ≤ m → Fintype.card B ≤ m →
    ∃ i, (j,k,i) ∈ CandidateList.indices cap ∧ Certified μ G g d h ((field (dyadicStart (2*j+k)) i:ℝ)/S) β

def PolynomialFamily (lo hi : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (C₀ γ : ℝ) : Prop :=
    ∃ (γ' c d : ℚ) (K A : ℕ), 0 < γ' ∧ (γ' : ℝ) ≤ γ ∧ 0 < c ∧ 0 < d ∧ 3 ≤ K ∧ 0 < A ∧
      ∀ m : ℕ, 1 ≤ m →
        let ℓ := Nat.clog 2 (m+1)
        let a := scale (K*ℓ)
        let cap := TailScales.cutoff A γ' (c*a/2)
        (CandidateList.indices cap).card ≤ 13*(cap+1)^3 ∧
        (cap:ℝ) ≤ 4 + (2*(A:ℝ)/c)^(γ':ℝ)⁻¹ * (2*((m:ℝ)+1))^((K:ℝ)/γ') ∧
        ∃ j k, CrossingPair μ a c cap j k ∧ ∀ S : ℝ, lo≤S → S≤hi → Listed S μ C₀ ((d:ℝ)*c*a^2/8) m cap j k

theorem of_tail (lo hi : ℝ) (lp : 0<lo) (lh : lo≤hi) (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ} {G C₀ L γ : ℝ}
    (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hcap : ∀ x, f x ≤ G)
    (hlaw : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hsym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hC : 2 ≤ C₀)
    (hL : 0 ≤ L) (hγ : 0 < γ)
    (tail : ∀ s : ℕ, 1 ≤ s → μ.real {x | (2:ℝ)^s < |x|} ≤ L/(s:ℝ)^γ) :
    PolynomialFamily lo hi μ C₀ γ := by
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
  obtain ⟨c,d,hc,hc1,hcb,hd,hdb⟩ := PaperConstants.rational_choices hJ (hJ.trans_le hJG)
    (lt_max_of_lt_left (by norm_num : (0:ℝ)<1) : 0 < max 1 (C₀*G)) hcν
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨η,hη,decoder⟩ := ScalarBlock.gap μ bounds hsym lip hJ hJG hr hC
  have hCpos : 0 < C₀ := by linarith
  obtain ⟨K,A,hK,hA,search⟩ := EllipticSchedule.candidates_of_tail lo hi lp lh μ hm h0 hcap hlaw hsym hCpos hη ht₁ hL hγ'₀ tail'
  refine ⟨γ',c,d,K,A,by exact_mod_cast hγ'₀,hγ'₁.le,hc,hd,hK,hA,?_⟩
  intro m hm1 ℓ a cap
  have hℓ : 1 ≤ ℓ := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simp; omega)
  have hmℓ : (m:ℝ) ≤ 2^ℓ := by
    exact_mod_cast (Nat.le_succ m).trans (Nat.le_pow_clog (by decide : 1<2) (m+1))
  obtain ⟨j,k,P,ht,small,sep,gain,fields⟩ := search ℓ m hℓ hmℓ hcR hc1
  refine ⟨CandidateList.count cap, TailScales.polynomial_cutoff A K m hγ'₀ hcR,j,k,P,?_⟩
  intro S hlo hhi U B F _ _ _ _ _ graph g des h v₀ coeff layout hcells hedges
  have posB := (div_pos (scale_pos j) hCpos).le.trans (layout.b_lower v₀ (des v₀))
  obtain ⟨i,hi,_,_,flo,fhi,_,prior⟩ := fields S hlo hhi coeff layout.range (g v₀) (des v₀)
    (layout.noFix v₀ _) (layout.a_range v₀ _) ((abs_of_nonneg posB).le.trans (layout.b_upper v₀ _))
    (layout.c_range v₀ _)
  have posS := lp.trans_le hlo
  have fieldPos : 0≤((field (dyadicStart (2*j+k)) i:ℝ)/S) := by unfold field dyadicStart; positivity
  have wpos : 0 ≤ CandidateScales.interaction μ coeff := by linarith only [flo,fhi]
  have dec := decoder graph g des h v₀ coeff layout m hm1 hcells hedges (scale_pos _) (scale_antitone P.order)
    ht.le hcb hdR hdb sep.le small.le fieldPos flo (fhi.le.trans (by linarith only [wpos]))
  refine ⟨i,CandidateList.contains P.lower_index P.order P.cap hi prior,weaken μ graph g des h ?_ dec⟩
  have margin := mul_le_mul_of_nonneg_left gain.le hdR.le
  linarith only [margin]

end MostLikelyDelaunay.EllipticCertificates
