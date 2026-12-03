-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullBudgetFrame
import MostLikelyDelaunay.HullBudgetJitter
import MostLikelyDelaunay.HullLabelDecoder

namespace MostLikelyDelaunay.HullBudget
open MeasureTheory ProbabilityTheory Set IncirclePolynomial
open HullAntiConcentration HullGaussianRegion HullFixedLabels
open HullGeometry HullSupport HullCalibration HullEdgePolynomial
open HullJitterGuard
open HullBridge HullBudgetParams HullBudgetFrame HullBudgetJitter

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

theorem opening_le_half {I : Type*} {c ℓ : ℝ} (hc : 0 ≤ c) (hℓ : 0 ≤ ℓ) (a : I→ℕ) (i : I) :
    opening c ℓ a i ≤ 1/2 := by
  have h : -c*(ℓ*a i) ≤ 0 := by
    have : 0 ≤ c*(ℓ*a i) := mul_nonneg hc (mul_nonneg hℓ (Nat.cast_nonneg _))
    linarith
  have r1 : Real.exp (-c*(ℓ*a i)) ≤ 1 := Real.exp_le_one_iff.mpr h
  have r0 : 0 < Real.exp (-c*(ℓ*a i)) := Real.exp_pos _
  change Real.exp (-c*(ℓ*a i))/(1+Real.exp (-c*(ℓ*a i))) ≤ 1/2
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem baseline {m : ℕ} {c ℓ : ℝ} (hc : 0 ≤ c) (hℓ : 0 ≤ ℓ) (a : Fin m→ℕ) :
    1/(2:ℝ)^m ≤ ∏ i,(1-opening c ℓ a i) := by
  have h (i : Fin m) : 1/2 ≤ 1-opening c ℓ a i := by
    have := opening_le_half hc hℓ a i; linarith
  calc 1/(2:ℝ)^m = ∏ _i : Fin m,(1/2:ℝ) := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_div_pow]
    _ ≤ ∏ i,(1-opening c ℓ a i) :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => h i)

noncomputable def centre (m : ℕ) : Point := (10*(m:ℝ),10*(m:ℝ)^2)

noncomputable def openingProduct {m : ℕ} (a : Fin m→ℕ) (A T : ℕ) : ℝ :=
  ∏ i,(1-opening (mass m+lam m A*T)⁻¹ (lam m A) a i)

noncomputable def instanceProb {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (V t h : ℕ)
    (L : Finset (Lab m)) : ℝ :=
  prob (centres cen (centre m)) (jittered s (HullJitterBits.jitter V t h (2*m+4))) L

theorem label_bounds {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) {A T : ℕ}
    (hA : HullDecoding.weight a Finset.univ ≤ A) (hT : T ≤ A) (s : Fin m→ℝ)
    (cen : Fin m→Point) (positive : ∀ i,0<s i)
    (cap : ∀ i,s i ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ))
    (near : ∀ i,|(cen i).1-(middle m i).1| ≤ s i/2 ∧ |(cen i).2-(middle m i).2| ≤ s i/2)
    {e : ℝ} (he : e+beta m A ≤ 2^10*(N m:ℝ)^2*beta m A)
    (fixed : ∀ S : Finset (Fin m),
      |((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
          (labelEvent (pos m) cen s (centre m) S)-
        openingProduct a A T*
          HullScore.score (mass m) (mass m+lam m A*T)⁻¹ (lam m A*HullDecoding.weight a S)| ≤
        (m+2:ℝ)*((m:ℝ)/2^q1 m A)+3*m*beta m A+e)
    (V t h : ℕ) (hV : 20*(m+1)^2 ≤ V) (low : ∀ i,1/(2:ℝ)^t ≤ s i)
    (err : 1/(2:ℝ)^h ≤ beta m A) :
    HullLabelDecoder.Bounds a T (fun S => target (A:=Anchor m) S) (instanceProb cen s V t h)
      (mass m) (lam m A) (openingProduct a A T) := by
  obtain ⟨lo,hi⟩ := mass_bounds hm
  have lp := lam_pos m A
  have bp := beta_pos m A
  have cap1 (i : Fin m) : s i ≤ 1 := (cap i).trans (limit_le_one m A)
  have box (j : Lab m) : boxed (centres cen (centre m) j) V := by
    rcases j with v | i | u
    · exact anchor_boxed hV v
    · have s1 := cap1 i
      exact candidate_boxed (c := cen i) hV i.isLt (by linarith [(near i).1])
        (by linarith [(near i).2])
    · exact probe_boxed hV
  have cpos : 0 ≤ (mass m+lam m A*T)⁻¹ := inv_nonneg.mpr (by
    have := mul_nonneg lp.le (Nat.cast_nonneg (α:=ℝ) T); linarith)
  have card : Fintype.card (Fin m) = m := Fintype.card_fin m
  have wle (S : Finset (Fin m)) : HullDecoding.weight a S ≤ A :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans hA
  have b1 : beta m A ≤ 2^10*(N m:ℝ)^2*beta m A := by
    have hN : (1:ℝ) ≤ (N m:ℝ)^2 := one_le_pow₀ (by unfold N; norm_cast; omega)
    nlinarith
  refine ⟨lo,hi,lp,lam_le_one m A,lam_mul_le hT,fun S => lam_mul_le (wle S),?_,?_,?_⟩
  · rw [card]; exact baseline cpos lp.le a
  · intro S
    rw [card]
    have j := jitter_label hm cen s (centre m) V t h positive cap1 low err (beta_le_one m A) box
      (target S)
    rw [fixed_label] at j
    have f := fixed S
    have b := canonical_budget m A he
    have tri := abs_sub_le (instanceProb cen s V t h (target S))
      (((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
        (labelEvent (pos m) cen s (centre m) S))
      (openingProduct a A T*
        HullScore.score (mass m) (mass m+lam m A*T)⁻¹ (lam m A*HullDecoding.weight a S))
    unfold instanceProb at tri ⊢
    linarith
  · intro L hL
    beta_reduce at hL ⊢
    rw [card]
    have one := single_le_other (centres cen (centre m))
      (jittered s (HullJitterBits.jitter V t h (2*m+4))) hL
    have j := jitter_other hm cen s (centre m) V t h positive cap1 low err (beta_le_one m A) box
    rw [fixed_other] at j
    have f := fixed_noncanonical hm s cen positive cap near
    have b := noncanonical_budget m A b1
    have j' := (abs_lt.mp j).2
    unfold instanceProb
    unfold centre at j' one ⊢
    linarith

theorem label_bounds_ideal {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) {A T : ℕ}
    (hA : HullDecoding.weight a Finset.univ ≤ A) (hT : T ≤ A) (d : Fin m→ℚ) (s : Fin m→ℝ)
    (shift : ∀ i,|(d i:ℝ)| ≤ 1/4) (positive : ∀ i,0<s i)
    (cap : ∀ i,s i ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ))
    (pe : ∀ i,|NormalCDF.phi (d i)-opening (mass m+lam m A*T)⁻¹ (lam m A) a i| ≤
      beta m A)
    (we : ∀ i : Fin m,|HullTuningScales.weight
      (frame (polygonEdge m i (probe m) (d i)) (Real.sqrt (polygonSquare m i))) (s i)-
        lam m A*(a i:ℝ)| ≤ beta m A)
    (V t h : ℕ) (hV : 20*(m+1)^2 ≤ V) (low : ∀ i,1/(2:ℝ)^t ≤ s i)
    (err : 1/(2:ℝ)^h ≤ beta m A) :
    HullLabelDecoder.Bounds a T (fun S => target (A:=Anchor m) S)
      (instanceProb (fun i => middle m i+(s i*d i)•outward m i) s V t h)
      (mass m) (lam m A) (openingProduct a A T) := by
  have near (i : Fin m) :
      |(middle m i+(s i*d i)•outward m i).1-(middle m i).1| ≤ s i/2 ∧
      |(middle m i+(s i*d i)•outward m i).2-(middle m i).2| ≤ s i/2 := by
    obtain ⟨d1,d2⟩ := displacement (cen := fun i => middle m i+(s i*d i)•outward m i)
      (d := fun i => (d i:ℝ)) positive (fun _ => rfl) i
    have q := mul_le_mul_of_nonneg_left (shift i) (positive i).le
    have p := positive i
    constructor <;> linarith
  have he : (0:ℝ)+beta m A ≤ 2^10*(N m:ℝ)^2*beta m A := by
    have hN : (1:ℝ) ≤ (N m:ℝ)^2 := one_le_pow₀ (by unfold N; norm_cast; omega)
    have bp := beta_pos m A
    nlinarith
  refine label_bounds hm a hA hT s (fun i => middle m i+(s i*d i)•outward m i) positive cap near
    he (fun S => ?_) V t h hV low err
  have f := fixed_canonical hm a hA d s (fun i => middle m i+(s i*d i)•outward m i)
    (fun _ => rfl) shift positive cap pe we S
  rw [add_zero]
  exact f

end MostLikelyDelaunay.HullBudget
