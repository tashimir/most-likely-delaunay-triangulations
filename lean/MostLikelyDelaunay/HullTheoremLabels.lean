-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTheoremLaw
import MostLikelyDelaunay.HullBudgetSpec
import MostLikelyDelaunay.HullCyclicTemplate

namespace MostLikelyDelaunay.HullTheoremLabels
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullLabelDecoder
open HullAntiConcentration HullGaussianRegion HullFixedLabels
open HullGeometry HullSupport HullCalibration HullEdgePolynomial
open HullJitterCoupling HullJitterGuard
open HullBridge HullBridgeFrame HullBudgetParams HullBudgetFrame
open HullBudgetJitter HullBudget HullBudgetSpec HullSpec
open HullTheoremLaw

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

abbrev DLab (m : ℕ) := HullCyclicTemplate.Lab m

def labelOrder (m : ℕ) : List (DLab m) :=
  (List.finRange (m+1)).map (fun j => .inl (.inl (.inl j))) ++
    [.inl (.inl (.inr true)), .inl (.inl (.inr false))] ++
    (List.finRange m).map (fun i => .inr i) ++ [.inl (.inr ())]

def siteOf (I : HullInstance) : DLab I.m → (ℚ×ℚ)×ℚ
  | .inl (.inl (.inl j)) => (lowerQ I.m j, I.tau)
  | .inl (.inl (.inr true)) => (upperRightQ I.m, I.tau)
  | .inl (.inl (.inr false)) => (upperLeftQ I.m, I.tau)
  | .inl (.inr _) => (probeCentreQ I.m, 1)
  | .inr i => (I.centre i, I.scale i)

theorem sites_eq (I : HullInstance) : I.sites = (labelOrder I.m).map (siteOf I) := by
  unfold HullInstance.sites HullInstance.vertexSites HullInstance.candidateSites labelOrder
  rw [← List.map_coe_finRange_eq_range, ← List.map_coe_finRange_eq_range]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

theorem mem_labelOrder {m : ℕ} (j : DLab m) : j ∈ labelOrder m := by
  rcases j with ((j | b) | u) | i
  · simp [labelOrder, List.mem_finRange]
  · cases b <;> simp [labelOrder]
  · simp [labelOrder]
  · simp [labelOrder, List.mem_finRange]

theorem length_labelOrder (m : ℕ) : (labelOrder m).length = 2*m+4 := by
  simp only [labelOrder, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]
  omega

theorem siteOf_mem (I : HullInstance) (j : DLab I.m) : siteOf I j ∈ I.sites := by
  rw [sites_eq]
  exact List.mem_map.mpr ⟨j, mem_labelOrder j, rfl⟩

noncomputable def physCentre (I : HullInstance) (j : DLab I.m) : Point := castP (siteOf I j).1

noncomputable def physScale (I : HullInstance) (j : DLab I.m) : ℝ := ((siteOf I j).2 : ℝ)

theorem castP_upperRight (m : ℕ) : castP (upperRightQ m) = upperRight m := by
  simp [castP, upperRightQ, upperRight]

theorem castP_upperLeft (m : ℕ) : castP (upperLeftQ m) = upperLeft m := by
  simp [castP, upperLeftQ, upperLeft]

theorem castP_probe (m : ℕ) : castP (probeCentreQ m) = centre m := by
  simp [castP, probeCentreQ, centre]

theorem physCentre_anchor (I : HullInstance) (v : Anchor I.m) :
    physCentre I (.inl (.inl v)) = pos I.m v := by
  rcases v with j | b
  · exact lower_cast I.m j
  · cases b
    · exact castP_upperLeft I.m
    · exact castP_upperRight I.m

theorem physCentre_probe (I : HullInstance) (u : Unit) :
    physCentre I (.inl (.inr u)) = centre I.m :=
  castP_probe I.m

theorem physCentre_cand (I : HullInstance) (i : Fin I.m) :
    physCentre I (.inr i) = castP (I.centre i) := rfl

theorem physScale_anchor (I : HullInstance) (v : Anchor I.m) :
    physScale I (.inl (.inl v)) = (I.tau:ℝ) := by
  rcases v with j | b
  · rfl
  · cases b <;> rfl

theorem physScale_probe (I : HullInstance) (u : Unit) : physScale I (.inl (.inr u)) = 1 := by
  show ((1:ℚ):ℝ) = 1
  exact Rat.cast_one

theorem physScale_cand (I : HullInstance) (i : Fin I.m) :
    physScale I (.inr i) = (I.scale i:ℝ) := rfl

theorem physCentre_relabel (I : HullInstance) :
    physCentre I = centres (fun i : Fin I.m => castP (I.centre i)) (centre I.m) ∘
      HullCyclicTemplate.relabel I.m := by
  funext j
  rcases j with ((v | u) | i)
  · exact physCentre_anchor I v
  · exact physCentre_probe I u
  · rfl

theorem physScale_relabel (I : HullInstance) :
    physScale I = jittered (fun i : Fin I.m => (I.scale i:ℝ)) (I.tau:ℝ) ∘
      HullCyclicTemplate.relabel I.m := by
  funext j
  rcases j with ((v | u) | i)
  · exact physScale_anchor I v
  · exact physScale_probe I u
  · rfl

noncomputable def labelProb (I : HullInstance) (H : Finset (DLab I.m)) : ℝ :=
  labelLaw (physCentre I) (physScale I) H

theorem labelProb_eq (I : HullInstance) (H : Finset (DLab I.m)) :
    labelProb I H = prob (centres (fun i : Fin I.m => castP (I.centre i)) (centre I.m))
      (jittered (fun i : Fin I.m => (I.scale i:ℝ)) (I.tau:ℝ))
      (H.map (HullCyclicTemplate.relabel I.m).toEmbedding) := by
  unfold labelProb
  rw [physCentre_relabel, physScale_relabel, labelLaw_equiv, labelLaw_eq]
  rfl

def polygon (m : ℕ) : Finset (Anchor m ⊕ Unit) := (Finset.univ : Finset (Anchor m)).disjSum ∅

theorem relabel_symm (m : ℕ) (x : Label (Anchor m) (Fin m)) :
    (HullCyclicTemplate.relabel m).symm x = HullCyclicTemplate.relabelInv m x :=
  rfl

theorem tag_map (m : ℕ) (S : Finset (Fin m)) :
    ((polygon m).disjSum S).map (HullCyclicTemplate.relabel m).toEmbedding =
      target (A := Anchor m) S := by
  ext x
  rw [Finset.mem_map_equiv, relabel_symm]
  rcases x with a | i | u
  · simp [HullCyclicTemplate.relabelInv, polygon, target]
  · simp [HullCyclicTemplate.relabelInv, polygon, target]
  · simp [HullCyclicTemplate.relabelInv, polygon, target]

theorem bounds_transport {J H H' : Type*} [Fintype J] {a : J → ℕ} {T : ℕ}
    {tag : Finset J → H} {pr : H → ℝ} {B ℓ Q : ℝ} (b : Bounds a T tag pr B ℓ Q)
    (e : H' → H) (inj : Function.Injective e) (tag' : Finset J → H')
    (htag : ∀ S, e (tag' S) = tag S) : Bounds a T tag' (fun h => pr (e h)) B ℓ Q := by
  refine ⟨b.lo, b.hi, b.step_pos, b.small, b.target, b.sizes, b.baseline, fun S => ?_,
    fun h hh => ?_⟩
  · rw [htag]
    exact b.precision S
  · apply b.outside
    intro S hS
    exact hh S (inj (by rw [htag]; exact hS))

private theorem coords_of_sq {x y δ : ℝ} (hδ : 0 ≤ δ) (h : x^2+y^2 ≤ δ^2) :
    |x| ≤ δ ∧ |y| ≤ δ := by
  have hx : x^2 ≤ δ^2 := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ δ^2 := by nlinarith [sq_nonneg x]
  have ax := Real.sqrt_le_sqrt hx
  have ay := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hδ] at ax ay
  exact ⟨ax,ay⟩

theorem beta_quarter (m A : ℕ) : beta m A ≤ 1/4 := by
  have h1 := beta_le m A
  have h2 : (1:ℝ)/2^m/2^16 ≤ 1/4 := by
    rw [div_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    nlinarith
  linarith

theorem rounding_budget (m A : ℕ) :
    24*(m:ℝ)*(beta m A/(N m:ℝ))+beta m A ≤ 2^10*(N m:ℝ)^2*beta m A := by
  have bp := beta_pos m A
  have Npos : (0:ℝ) < N m := by unfold N; positivity
  have N1 : (1:ℝ) ≤ N m := by unfold N; norm_cast; omega
  have hN : (N m:ℝ) = 2*m+4 := by unfold N; push_cast; ring
  have h1 : 24*(m:ℝ)*(beta m A/(N m:ℝ)) ≤ 12*beta m A := by
    rw [show 24*(m:ℝ)*(beta m A/(N m:ℝ)) = 24*(m:ℝ)*beta m A/(N m:ℝ) by
      ring,div_le_iff₀ Npos,hN]
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have h2 : (1:ℝ) ≤ (N m:ℝ)^2 := one_le_pow₀ N1
  nlinarith

section
variable {a : List ℕ} {T : ℕ} {I : HullInstance}

theorem spec_positive (spec : HullInstanceSpec a T I) (i : Fin I.m) : 0 < (I.scale i:ℝ) := by
  exact_mod_cast spec.scale_pos i i.isLt

theorem spec_cap (spec : HullInstanceSpec a T I) (i : Fin I.m) :
    (I.scale i:ℝ) ≤ ((HullScaleBudget.limit (U I.m) I.m a.sum:ℚ):ℝ) := by
  have h := spec.scale_le i i.isLt
  rw [spec.budgetU] at h
  exact_mod_cast h

theorem spec_close (spec : HullInstanceSpec a T I) (i : Fin I.m) :
    ((castP (I.centre i)).1-(middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).1)^2+
    ((castP (I.centre i)).2-(middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).2)^2 ≤
      ((I.scale i:ℝ)*(beta I.m a.sum/(N I.m:ℝ)))^2 := by
  have hb := spec_beta spec
  have h := spec.rounding i i.isLt
  unfold HullInstance.idealCentre at h
  rw [normal_eq,hb] at h
  exact le_of_le_of_eq h (by rw [mul_div_assoc]; rfl)

theorem spec_near (spec : HullInstanceSpec a T I) (i : Fin I.m) :
    |(castP (I.centre i)).1-(middle I.m i).1| ≤ (I.scale i:ℝ)/2 ∧
    |(castP (I.centre i)).2-(middle I.m i).2| ≤ (I.scale i:ℝ)/2 := by
  have bp := beta_pos I.m a.sum
  have Npos : (0:ℝ) < N I.m := by unfold N; positivity
  have N1 : (1:ℝ) ≤ N I.m := by unfold N; norm_cast; omega
  have hδ : 0 ≤ beta I.m a.sum/(N I.m:ℝ) := div_nonneg bp.le Npos.le
  have δβ : beta I.m a.sum/(N I.m:ℝ) ≤ beta I.m a.sum := div_le_self bp.le N1
  have b4 := beta_quarter I.m a.sum
  have positive (j : Fin I.m) : 0 < (I.scale j:ℝ) := spec_positive spec j
  have shift (j : Fin I.m) : |(I.shift j:ℝ)| ≤ 1/4 := spec.shift_small j j.isLt
  obtain ⟨c1,c2⟩ := coords_of_sq (mul_nonneg (positive i).le hδ) (spec_close spec i)
  obtain ⟨d1,d2⟩ := displacement
    (cen := fun i : Fin I.m => middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i)
    (s := fun i : Fin I.m => (I.scale i:ℝ)) (d := fun i : Fin I.m => (I.shift i:ℝ))
    positive (fun _ => rfl) i
  have t1 := abs_sub_le (castP (I.centre i)).1
    (middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).1 (middle I.m i).1
  have t2 := abs_sub_le (castP (I.centre i)).2
    (middle I.m i+((I.scale i:ℝ)*(I.shift i:ℝ))•outward I.m i).2 (middle I.m i).2
  have q := mul_le_mul_of_nonneg_left (shift i) (positive i).le
  have r := mul_le_mul_of_nonneg_left (show beta I.m a.sum/(N I.m:ℝ) ≤ 1/4 by linarith)
    (positive i).le
  constructor <;> linarith

theorem spec_fixed (spec : HullInstanceSpec a T I) (hm : 0 < I.m) (S : Finset (Fin I.m)) :
    |((Measure.pi (fun _ : Fin I.m => standardPair)).prod standardPair).real
        (labelEvent (pos I.m) (fun i : Fin I.m => castP (I.centre i))
          (fun i : Fin I.m => (I.scale i:ℝ)) (centre I.m) S)-
      openingProduct (fun j : Fin I.m => a.getD j 0) a.sum T*
        HullScore.score (mass I.m) (mass I.m+lam I.m a.sum*T)⁻¹
          (lam I.m a.sum*HullDecoding.weight (fun j : Fin I.m => a.getD j 0) S)| ≤
      (I.m+2:ℝ)*((I.m:ℝ)/2^q1 I.m a.sum)+3*I.m*beta I.m a.sum+
        24*(I.m:ℝ)*(beta I.m a.sum/(N I.m:ℝ)) := by
  have hb := spec_beta spec
  have hl := spec_lambda spec
  have bp := beta_pos I.m a.sum
  have Npos : (0:ℝ) < N I.m := by unfold N; positivity
  have N1 : (1:ℝ) ≤ N I.m := by unfold N; norm_cast; omega
  have hδ : 0 ≤ beta I.m a.sum/(N I.m:ℝ) := div_nonneg bp.le Npos.le
  have δβ : beta I.m a.sum/(N I.m:ℝ) ≤ beta I.m a.sum := div_le_self bp.le N1
  have b4 := beta_quarter I.m a.sum
  have hA : HullDecoding.weight (fun j : Fin I.m => a.getD j 0) Finset.univ ≤ a.sum :=
    (weight_getD a spec.items).le
  have positive (j : Fin I.m) : 0 < (I.scale j:ℝ) := spec_positive spec j
  have cap (j : Fin I.m) := spec_cap spec j
  have shift (j : Fin I.m) : |(I.shift j:ℝ)| ≤ 1/4 := spec.shift_small j j.isLt
  have pe (j : Fin I.m) : |NormalCDF.phi (I.shift j)-
      opening (mass I.m+lam I.m a.sum*T)⁻¹ (lam I.m a.sum) (fun j : Fin I.m => a.getD j 0) j| ≤
        beta I.m a.sum := by
    have h := spec.opening_close j j.isLt
    rw [probeMass_eq,hl,hb] at h
    exact h
  have we (j : Fin I.m) : |HullTuningScales.weight
      (frame (polygonEdge I.m j (probe I.m) (I.shift j)) (Real.sqrt (polygonSquare I.m j)))
        (I.scale j)-lam I.m a.sum*((a.getD j 0:ℕ):ℝ)| ≤ beta I.m a.sum := by
    have h := spec.cap_close j j.isLt
    rw [edgeQ_eq,hl,hb] at h
    exact h
  have conf (j : Fin I.m) : (I.scale j:ℝ)*(|(I.shift j:ℝ)|+beta I.m a.sum/(N I.m:ℝ)+
      ((q1 I.m a.sum:ℝ)+2)) ≤ 1/((I.m:ℝ)+1) :=
    (mul_le_mul_of_nonneg_left (by linarith [shift j]) (positive j).le).trans
      (scale_room (q1_le I.m a.sum) (positive j).le (cap j))
  have h := HullRoundScore.rounded_polygon_score hm (fun j : Fin I.m => a.getD j 0)
    (fun i : Fin I.m => castP (I.centre i)) (fun i : Fin I.m => (I.scale i:ℝ))
    (fun i : Fin I.m => I.shift i) positive hδ (by linarith) (spec_close spec) shift (probe I.m)
    (lam_pos _ _).le bp.le (lam_mul_le hA) pe we (q1 I.m a.sum) (q1_pos _ _) conf S
  simp only [probe_cast] at h
  exact h.trans_eq (by ring)

theorem spec_box (spec : HullInstanceSpec a T I) (j : Lab I.m) :
    boxed (centres (fun i : Fin I.m => castP (I.centre i)) (centre I.m) j) I.jitterBox := by
  have h : boxed (physCentre I ((HullCyclicTemplate.relabel I.m).symm j)) I.jitterBox :=
    spec.tau_box _ (siteOf_mem I _)
  rw [physCentre_relabel, Function.comp_apply, Equiv.apply_symm_apply] at h
  exact h

end

theorem label_bounds_box {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) {A T : ℕ}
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
    (V t h : ℕ) (box : ∀ j, boxed (centres cen (centre m) j) V) (low : ∀ i,1/(2:ℝ)^t ≤ s i)
    (err : 1/(2:ℝ)^h ≤ beta m A) :
    HullLabelDecoder.Bounds a T (fun S => target (A:=Anchor m) S) (instanceProb cen s V t h)
      (mass m) (lam m A) (openingProduct a A T) := by
  obtain ⟨lo,hi⟩ := mass_bounds hm
  have lp := lam_pos m A
  have bp := beta_pos m A
  have cap1 (i : Fin m) : s i ≤ 1 := (cap i).trans (limit_le_one m A)
  have cpos : 0 ≤ (mass m+lam m A*T)⁻¹ := inv_nonneg.mpr (by
    have := mul_nonneg lp.le (Nat.cast_nonneg (α:=ℝ) T); linarith)
  have card : Fintype.card (Fin m) = m := Fintype.card_fin m
  have wle (S : Finset (Fin m)) : HullDecoding.weight a S ≤ A :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans hA
  have b1 : beta m A ≤ 2^10*(N m:ℝ)^2*beta m A := by
    have hN : (1:ℝ) ≤ (N m:ℝ)^2 := one_le_pow₀ (by unfold N; norm_cast; omega)
    nlinarith
  refine ⟨lo,hi,lp,lam_le_one m A,lam_mul_le hT,fun S => lam_mul_le (wle S),?_,?_,?_⟩
  · rw [card]; exact HullBudget.baseline cpos lp.le a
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
    have b := HullBudgetParams.noncanonical_budget m A b1
    have j' := (abs_lt.mp j).2
    unfold instanceProb
    unfold centre at j' one ⊢
    linarith

section
variable {a : List ℕ} {T : ℕ} {I : HullInstance}

theorem spec_label_bounds' (spec : HullInstanceSpec a T I) (hm : 0 < I.m) (hT : T ≤ a.sum) :
    HullLabelDecoder.Bounds (fun j : Fin I.m => a.getD j 0) T
      (fun S => target (A:=Anchor I.m) S)
      (prob (centres (fun i : Fin I.m => castP (I.centre i)) (centre I.m))
        (jittered (fun i : Fin I.m => (I.scale i:ℝ)) (I.tau:ℝ)))
      (mass I.m) (lam I.m a.sum) (openingProduct (fun j : Fin I.m => a.getD j 0) a.sum T) := by
  have hb := spec_beta spec
  have hA : HullDecoding.weight (fun j : Fin I.m => a.getD j 0) Finset.univ ≤ a.sum :=
    (weight_getD a spec.items).le
  rw [spec.tau]
  exact label_bounds_box hm (fun j : Fin I.m => a.getD j 0) hA hT
    (fun i : Fin I.m => (I.scale i:ℝ)) (fun i : Fin I.m => castP (I.centre i))
    (spec_positive spec) (spec_cap spec) (spec_near spec) (rounding_budget I.m a.sum)
    (spec_fixed spec hm) I.jitterBox I.jitterScale I.jitterError (spec_box spec)
    (fun i => spec.tau_scale.2 i i.isLt) (by rw [← hb]; exact spec.tau_error)

theorem labels_bounds (spec : HullInstanceSpec a T I) (hm : 0 < I.m) (hT : T ≤ a.sum) :
    Bounds (fun j : Fin I.m => a.getD j 0) T (fun S => (polygon I.m).disjSum S) (labelProb I)
      (mass I.m) (lam I.m a.sum) (openingProduct (fun j : Fin I.m => a.getD j 0) a.sum T) := by
  have t := bounds_transport (spec_label_bounds' spec hm hT)
    (fun H : Finset (DLab I.m) => H.map (HullCyclicTemplate.relabel I.m).toEmbedding)
    (Finset.map_injective _) (fun S => (polygon I.m).disjSum S) (tag_map I.m)
  have e : labelProb I = fun H => prob (centres (fun i : Fin I.m => castP (I.centre i))
      (centre I.m)) (jittered (fun i : Fin I.m => (I.scale i:ℝ)) (I.tau:ℝ))
      (H.map (HullCyclicTemplate.relabel I.m).toEmbedding) :=
    funext (labelProb_eq I)
  rw [e]
  exact t

end

end MostLikelyDelaunay.HullTheoremLabels
