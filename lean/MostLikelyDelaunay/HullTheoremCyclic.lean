-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullTheoremLabels
import MostLikelyDelaunay.HullTheoremJitter
import MostLikelyDelaunay.HullCyclicOutside

namespace MostLikelyDelaunay.HullTheoremCyclic
open MeasureTheory ProbabilityTheory Set IncirclePolynomial HullLabelDecoder HullCyclic
open HullAntiConcentration HullGaussianRegion HullFixedLabels
open HullGeometry HullSupport HullCalibration HullEdgePolynomial
open HullJitterCoupling HullJitterGuard HullJitterBall
open HullBridge HullBridgeFrame HullBudgetParams HullBudgetFrame
open HullBudgetJitter HullBudget HullBudgetSpec HullSpec
open HullTheoremLaw HullTheoremLabels HullTheoremJitter
open HullCyclicTemplate (relabel template place)

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

section
variable {m : ℕ}

noncomputable def dcentres (cen : Fin m → Point) (o : Point) : DLab m → Point :=
  centres cen o ∘ relabel m

noncomputable def dscales (s : Fin m → ℝ) : DLab m → ℝ := scales s ∘ relabel m

noncomputable def djittered (s : Fin m → ℝ) (τ : ℝ) : DLab m → ℝ := jittered s τ ∘ relabel m

def splitD (z : DLab m → Point) : (Fin m → Point) × Point :=
  (fun i => z (.inr i), z (.inl (.inr ())))

theorem splitD_preserving (m : ℕ) :
    MeasurePreserving (splitD (m := m)) (Measure.pi fun _ : DLab m => standardPair)
      ((Measure.pi fun _ : Fin m => standardPair).prod standardPair) := by
  have e := measurePreserving_piCongrLeft (α := fun _ : Lab m => Point)
    (fun _ => standardPair) (relabel m)
  have eq : splitD (m := m) =
      split ∘ (MeasurableEquiv.piCongrLeft (fun _ : Lab m => Point) (relabel m)) := by
    funext z
    refine Prod.ext (funext fun i => ?_) ?_
    · exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Lab m => Point)
        (relabel m) z (.inr i)).symm
    · exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Lab m => Point)
        (relabel m) z (.inl (.inr ()))).symm
  rw [eq]
  exact (split_preserving m).comp e

theorem site_place (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point) (z : DLab m → Point) :
    site (dcentres cen o) (dscales s) z =
      place (fun i => cen i + s i • (splitD z).1 i) (o + (splitD z).2) := by
  funext k
  rcases k with ((a | u) | i)
  · show pos m a + (0:ℝ) • z (.inl (.inl a)) = pos m a
    rw [zero_smul, add_zero]
  · cases u
    show o + (1:ℝ) • z (.inl (.inr ())) = o + z (.inl (.inr ()))
    rw [one_smul]
  · rfl

theorem cyclic_fixed (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point)
    (h : Boundary (Anchor m ⊕ Unit) (Fin m)) :
    (Measure.pi fun _ : DLab m => standardPair).real
        {z | realizes (site (dcentres cen o) (dscales s) z) h} =
      ((Measure.pi fun _ : Fin m => standardPair).prod standardPair).real
        (HullCyclicOutside.cyclicEvent cen s o h) := by
  have e : {z : DLab m → Point | realizes (site (dcentres cen o) (dscales s) z) h} =
      splitD ⁻¹' HullCyclicOutside.cyclicEvent cen s o h := by
    ext z
    show realizes (site (dcentres cen o) (dscales s) z) h ↔
      realizes (place (fun i => cen i + s i • (splitD z).1 i) (o + (splitD z).2)) h
    rw [site_place]
  rw [e]
  exact (splitD_preserving m).measureReal_preimage
    (HullCyclicOutside.cyclicEvent_meas cen s o h).nullMeasurableSet

theorem label_fixed (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point) (S : Finset (Fin m)) :
    (Measure.pi fun _ : DLab m => standardPair).real (splitD ⁻¹' labelEvent (pos m) cen s o S) =
      ((Measure.pi fun _ : Fin m => standardPair).prod standardPair).real
        (labelEvent (pos m) cen s o S) :=
  (splitD_preserving m).measureReal_preimage (labels_meas cen s o (target S)).nullMeasurableSet

theorem outside_meas (cen : Fin m → Point) (s : Fin m → ℝ) :
    MeasurableSet (HullLabelEvent.outside cen s) := by
  apply MeasurableSet.compl
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.inter <;> apply measurableSet_le _ measurable_const <;> fun_prop

theorem outside_fixed (cen : Fin m → Point) (s : Fin m → ℝ) :
    (Measure.pi fun _ : DLab m => standardPair).real
        (splitD ⁻¹' (HullLabelEvent.outside cen s ×ˢ (univ : Set Point))) =
      (Measure.pi fun _ : Fin m => standardPair).real (HullLabelEvent.outside cen s) := by
  rw [(splitD_preserving m).measureReal_preimage
    ((outside_meas cen s).prod MeasurableSet.univ).nullMeasurableSet,
    measureReal_prod_prod, probReal_univ, mul_one]

theorem zero_anchor (s : Fin m → ℝ) (positive : ∀ i, 0 < s i) {j : DLab m}
    (hj : dscales s j = 0) : ∃ v, j = .inl (.inl v) := by
  rcases j with ((v | u) | i)
  · exact ⟨v, rfl⟩
  · exact absurd (show (1:ℝ) = 0 from hj) one_ne_zero
  · exact absurd (show s i = 0 from hj) (positive i).ne'

theorem fixed_pairs (hm : 0 < m) (cen : Fin m → Point) (o : Point) (s : Fin m → ℝ)
    (positive : ∀ i, 0 < s i) (i j : DLab m) (ne : i ≠ j) (hi : dscales s i = 0)
    (hj : dscales s j = 0) : 1 ≤ sqDist (dcentres cen o i) (dcentres cen o j) := by
  obtain ⟨v, rfl⟩ := zero_anchor s positive hi
  obtain ⟨w, rfl⟩ := zero_anchor s positive hj
  exact HullAnchorMargins.pair hm v w (fun e => ne (by rw [e]))

theorem fixed_triples (hm : 0 < m) (cen : Fin m → Point) (o : Point) (s : Fin m → ℝ)
    (positive : ∀ i, 0 < s i) (i j l : DLab m) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hi : dscales s i = 0) (hj : dscales s j = 0) (hl : dscales s l = 0) :
    1 ≤ |orient (dcentres cen o i) (dcentres cen o j) (dcentres cen o l)| := by
  obtain ⟨v, rfl⟩ := zero_anchor s positive hi
  obtain ⟨w, rfl⟩ := zero_anchor s positive hj
  obtain ⟨u, rfl⟩ := zero_anchor s positive hl
  exact HullAnchorMargins.triple hm v w u (fun e => ij (by rw [e]))
    (fun e => il (by rw [e])) (fun e => jl (by rw [e]))

theorem dscale_cases (s : Fin m → ℝ) {t : ℕ} (low : ∀ i, 1/(2:ℝ)^t ≤ s i) (j : DLab m) :
    dscales s j = 0 ∨ 1/(2:ℝ)^t ≤ dscales s j := by
  rcases j with ((v | u) | i)
  · exact Or.inl rfl
  · right
    show 1/(2:ℝ)^t ≤ 1
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  · exact Or.inr (low i)

theorem dscale_le (s : Fin m → ℝ) (cap : ∀ i, s i ≤ 1) (j : DLab m) : dscales s j ≤ 1 := by
  rcases j with ((v | u) | i)
  · show (0:ℝ) ≤ 1
    norm_num
  · exact le_refl (1:ℝ)
  · exact cap i

theorem positive_dscale (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0) (τ : ℝ) (j : DLab m) :
    djittered s τ j = positiveScale (dscales s j) τ :=
  (congrFun (positive_scale s hs τ) (relabel m j)).symm

theorem card_dlab (m : ℕ) : Fintype.card (DLab m) = 2*m+4 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  omega

theorem cyclic_label (hm : 0 < m) (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point) {t : ℕ}
    (low : ∀ i, 1/(2:ℝ)^t ≤ s i) (S : Finset (Fin m)) :
    |((Measure.pi fun _ : Fin m => standardPair).prod standardPair).real
        (HullCyclicOutside.cyclicEvent cen s o (canonicalBoundary (template m) S)) -
      ((Measure.pi fun _ : Fin m => standardPair).prod standardPair).real
        (labelEvent (pos m) cen s o S)| ≤
      (Measure.pi fun _ : Fin m => standardPair).real (HullLabelEvent.outside cen s) := by
  have positive (i : Fin m) : 0 < s i := lt_of_lt_of_le (by positivity) (low i)
  have one : (1:ℝ)/2^t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have null := general_null (dcentres cen o) (dscales s) (s₀ := 1/(2:ℝ)^t) (by positivity) one
    (dscale_cases s low) (fixed_pairs hm cen o s positive) (fixed_triples hm cen o s positive)
  rw [← cyclic_fixed, ← label_fixed, ← outside_fixed]
  refine (agree_bound (Measure.pi fun _ : DLab m => standardPair) _ _
    (splitD ⁻¹' (HullLabelEvent.outside cen s ×ˢ (univ : Set Point)) ∪
      collinear (dcentres cen o) (dscales s)) ?_).trans ?_
  · intro z hz
    have hout : (splitD z).1 ∉ HullLabelEvent.outside cen s :=
      fun h => hz (Or.inl ⟨h, trivial⟩)
    have hgen : z ∉ collinear (dcentres cen o) (dscales s) := fun h => hz (Or.inr h)
    have hin : (splitD z).1 ∈ ⋂ i : Fin m,
        {x : Fin m → Point | |(cen i + s i • x i).1 - (middle m i).1| ≤ 1/(m+1:ℝ)} ∩
          {x : Fin m → Point | |(cen i + s i • x i).2 - (middle m i).2| ≤ 1} := by
      by_contra hc
      exact hout hc
    have g := Set.mem_iInter.mp hin
    have general : ∀ a b c : DLab m, a ≠ b → a ≠ c → b ≠ c →
        orient (place (fun i => cen i + s i • (splitD z).1 i) (o + (splitD z).2) a)
          (place (fun i => cen i + s i • (splitD z).1 i) (o + (splitD z).2) b)
          (place (fun i => cen i + s i • (splitD z).1 i) (o + (splitD z).2) c) ≠ 0 := by
      intro a b c ab ac bc h0
      apply hgen
      refine ⟨a, b, c, ab, ac, bc, ?_⟩
      rw [site_place]
      exact h0
    have key := HullCyclicGeometry.realizes_iff_labelEvent hm cen s o S (splitD z).1
      (splitD z).2 (fun i => (g i).1) (fun i => (g i).2) general
    show realizes (site (dcentres cen o) (dscales s) z) (canonicalBoundary (template m) S) ↔
      splitD z ∈ labelEvent (pos m) cen s o S
    rw [site_place]
    exact key
  · exact (measureReal_union_le _ _).trans (le_of_eq (by rw [null, add_zero]))

theorem cyclic_jitter (hm : 0 < m) (cen : Fin m → Point) (s : Fin m → ℝ) (o : Point)
    (V t h : ℕ) {β : ℝ} (positive : ∀ i, 0 < s i) (cap : ∀ i, s i ≤ 1)
    (low : ∀ i, 1/(2:ℝ)^t ≤ s i) (err : 1/(2:ℝ)^h ≤ β) (small : β ≤ 1)
    (box : ∀ j : Lab m, boxed (centres cen o j) V) (hb : Boundary (Anchor m ⊕ Unit) (Fin m)) :
    |(Measure.pi fun _ : DLab m => standardPair).real {z | realizes
        (site (dcentres cen o) (djittered s (HullJitterBits.jitter V t h (2*m+4) : ℝ)) z)
          hb} -
      (Measure.pi fun _ : DLab m => standardPair).real
        {z | realizes (site (dcentres cen o) (dscales s) z) hb}| < β := by
  have one : (1:ℝ)/2^t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have r := replace_boundary (dcentres cen o) (dscales s) V t h (2*m+4) (card_dlab m)
    (by omega) (s₀ := 1/(2:ℝ)^t) le_rfl err small one (dscale_cases s low) (dscale_le s cap)
    (fun j => box (relabel m j)) (fixed_pairs hm cen o s positive)
    (fixed_triples hm cen o s positive)
    (djittered s (HullJitterBits.jitter V t h (2*m+4) : ℝ))
    (positive_dscale s (fun i => (positive i).ne') _) hb
  rwa [abs_sub_comm] at r

end

noncomputable def cycProb {m : ℕ} (cen : Fin m → Point) (s : Fin m → ℝ) (V t h : ℕ)
    (hb : Boundary (Anchor m ⊕ Unit) (Fin m)) : ℝ :=
  (Measure.pi fun _ : DLab m => standardPair).real {z | realizes
    (site (dcentres cen (centre m)) (djittered s (HullJitterBits.jitter V t h (2*m+4) : ℝ))
      z) hb}

private theorem chain3 {x y z w a b c d : ℝ} (h1 : |x - y| < a) (h2 : |y - z| ≤ b)
    (h3 : |z - w| ≤ c) (h : a + b + c ≤ d) : |x - w| ≤ d := by
  have t1 := abs_sub_le x y w
  have t2 := abs_sub_le y z w
  linarith

theorem cyclic_bounds_box {m : ℕ} (hm : 0<m) (a : Fin m→ℕ) {A T : ℕ}
    (hA : HullDecoding.weight a Finset.univ ≤ A) (hT : T ≤ A) (s : Fin m→ℝ)
    (cen : Fin m→Point) (positive : ∀ i,0<s i)
    (cap : ∀ i,s i ≤ ((HullScaleBudget.limit (U m) m A:ℚ):ℝ))
    (near : ∀ i,|(cen i).1-(middle m i).1| ≤ s i/2 ∧ |(cen i).2-(middle m i).2| ≤ s i/2)
    {e : ℝ} (he : e+beta m A+m*beta m A ≤ 2^10*(N m:ℝ)^2*beta m A)
    (fixed : ∀ S : Finset (Fin m),
      |((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
          (labelEvent (pos m) cen s (centre m) S)-
        openingProduct a A T*
          HullScore.score (mass m) (mass m+lam m A*T)⁻¹ (lam m A*HullDecoding.weight a S)| ≤
        (m+2:ℝ)*((m:ℝ)/2^q1 m A)+3*m*beta m A+e)
    (V t h : ℕ) (box : ∀ j, boxed (centres cen (centre m) j) V) (low : ∀ i,1/(2:ℝ)^t ≤ s i)
    (err : 1/(2:ℝ)^h ≤ beta m A) :
    Bounds a T (canonicalBoundary (template m)) (cycProb cen s V t h)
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
  have room1 (i : Fin m) := centre_room (q1_le m A) (positive i).le (cap i) (near i).1 (near i).2
  have room2 (i : Fin m) :=
    centre_room (threshold_le m A) (positive i).le (cap i) (near i).1 (near i).2
  have ob := HullLabelEvent.outside_probability cen s (q1 m A) (q1_pos m A)
    (fun i => (room1 i).1) (fun i => (room1 i).2)
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have mq : (m:ℝ)/2^q1 m A ≤ m*beta m A := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (tail_le m A) hm0
  refine ⟨lo,hi,lp,lam_le_one m A,lam_mul_le hT,fun S => lam_mul_le (wle S),?_,?_,?_⟩
  · rw [card]; exact HullBudget.baseline cpos lp.le a
  · intro S
    rw [card]
    have j := cyclic_jitter hm cen s (centre m) V t h positive cap1 low err (beta_le_one m A) box
      (canonicalBoundary (template m) S)
    rw [cyclic_fixed] at j
    have c := (cyclic_label hm cen s (centre m) low S).trans ob
    have b := canonical_budget m A (e := e+beta m A+(m:ℝ)/2^q1 m A) (by linarith)
    exact chain3 j c (fixed S) (by linarith)
  · intro hb hh
    rw [card]
    have j := cyclic_jitter hm cen s (centre m) V t h positive cap1 low err (beta_le_one m A) box hb
    rw [cyclic_fixed] at j
    have nb := HullCyclicOutside.noncanonical_budget (q := 2*m+6) hm (by omega) cen s
      (fun i => (room2 i).1) (fun i => (room2 i).2) hb hh
    have bb := HullBudgetParams.noncanonical_budget m A b1
    have j' := (abs_lt.mp j).2
    unfold centre at j'
    have goal : cycProb cen s V t h hb ≤ 1/(2:ℝ)^m/16 := by
      unfold cycProb centre
      linarith
    exact goal

theorem cyclic_budget (m A : ℕ) :
    24*(m:ℝ)*(beta m A/(N m:ℝ))+beta m A+m*beta m A ≤ 2^10*(N m:ℝ)^2*beta m A := by
  have bp := beta_pos m A
  have Npos : (0:ℝ) < N m := by unfold N; positivity
  have hN : (N m:ℝ) = 2*m+4 := by unfold N; push_cast; ring
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have h1 : 24*(m:ℝ)*(beta m A/(N m:ℝ)) ≤ 12*beta m A := by
    rw [show 24*(m:ℝ)*(beta m A/(N m:ℝ)) = 24*(m:ℝ)*beta m A/(N m:ℝ) by ring,
      div_le_iff₀ Npos, hN]
    nlinarith
  have key : (13:ℝ)+m ≤ 2^10*(N m:ℝ)^2 := by rw [hN]; nlinarith
  have k2 := mul_le_mul_of_nonneg_right key bp.le
  nlinarith

noncomputable def boundaryProb (I : HullInstance) (h : Boundary (Anchor I.m ⊕ Unit) (Fin I.m)) :
    ℝ :=
  boundaryLaw (physCentre I) (physScale I) h

section
variable {a : List ℕ} {T : ℕ} {I : HullInstance}

theorem boundaryProb_eq (spec : HullInstanceSpec a T I) :
    boundaryProb I = cycProb (fun i : Fin I.m => castP (I.centre i))
      (fun i : Fin I.m => (I.scale i:ℝ)) I.jitterBox I.jitterScale I.jitterError := by
  funext h
  unfold boundaryProb
  rw [boundaryLaw_eq, physCentre_relabel, physScale_relabel, spec.tau]
  rfl

theorem cyclic_bounds (spec : HullInstanceSpec a T I) (hm : 0 < I.m) (hT : T ≤ a.sum) :
    Bounds (fun j : Fin I.m => a.getD j 0) T (canonicalBoundary (template I.m)) (boundaryProb I)
      (mass I.m) (lam I.m a.sum) (openingProduct (fun j : Fin I.m => a.getD j 0) a.sum T) := by
  have hb := spec_beta spec
  have hA : HullDecoding.weight (fun j : Fin I.m => a.getD j 0) Finset.univ ≤ a.sum :=
    (weight_getD a spec.items).le
  rw [boundaryProb_eq spec]
  exact cyclic_bounds_box hm (fun j : Fin I.m => a.getD j 0) hA hT
    (fun i : Fin I.m => (I.scale i:ℝ)) (fun i : Fin I.m => castP (I.centre i))
    (spec_positive spec) (spec_cap spec) (spec_near spec) (cyclic_budget I.m a.sum)
    (spec_fixed spec hm) I.jitterBox I.jitterScale I.jitterError (spec_box spec)
    (fun i => spec.tau_scale.2 i i.isLt) (by rw [← hb]; exact spec.tau_error)

end

end MostLikelyDelaunay.HullTheoremCyclic
