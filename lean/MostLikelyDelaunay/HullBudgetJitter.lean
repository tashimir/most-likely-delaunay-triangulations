-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullJitterBits
import MostLikelyDelaunay.HullAnchorMargins
import MostLikelyDelaunay.HullNoncanonical

namespace MostLikelyDelaunay.HullBudgetJitter
open MeasureTheory ProbabilityTheory Set IncirclePolynomial
open HullAntiConcentration HullGaussianRegion HullFixedLabels
open HullJitterCoupling HullJitterGuard HullJitterBall
open HullGeometry HullSupport

local instance : IsProbabilityMeasure standardPair := inferInstanceAs
  (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

abbrev Lab (m : ℕ) := Label (Anchor m) (Fin m)

theorem card_lab (m : ℕ) : Fintype.card (Lab m) = 2*m+4 := by
  simp [Lab, Label, Anchor, Fintype.card_sum]; ring

noncomputable def centres {m : ℕ} (cen : Fin m→Point) (o : Point) : Lab m→Point
  | .inl v => pos m v
  | .inr (.inl i) => cen i
  | .inr (.inr _) => o

noncomputable def scales {m : ℕ} (s : Fin m→ℝ) : Lab m→ℝ
  | .inl _ => 0
  | .inr (.inl i) => s i
  | .inr (.inr _) => 1

noncomputable def jittered {m : ℕ} (s : Fin m→ℝ) (τ : ℝ) : Lab m→ℝ
  | .inl _ => τ
  | .inr (.inl i) => s i
  | .inr (.inr _) => 1

def split {m : ℕ} (z : Lab m→Point) : (Fin m→Point) × Point :=
  (fun i => z (.inr (.inl i)),z (.inr (.inr ())))

def labelsAre {ι : Type*} (p : ι→Point) (L : Finset ι) : Prop := ∀ j,j ∈ L ↔ vertex p j

noncomputable def prob {m : ℕ} (c : Lab m→Point) (σ : Lab m→ℝ) (L : Finset (Lab m)) : ℝ :=
  (Measure.pi (fun _ : Lab m => standardPair)).real {z | labelsAre (site c σ z) L}

def noncanonical {m : ℕ} (p : Lab m→Point) : Prop :=
  ∀ S : Finset (Fin m),¬labelsAre p (target S)

theorem site_split {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point) (z : Lab m→Point) :
    site (centres cen o) (scales s) z = location (pos m) cen s o (split z) := by
  funext j
  rcases j with v | i | u
  · simp [site,HullJitterTriples.location,centres,scales,location]
  · rfl
  · cases u
    simp [site,HullJitterTriples.location,centres,scales,location,split]

theorem labels_meas {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (L : Finset (Lab m)) :
    MeasurableSet {x : (Fin m→Point) × Point | labelsAre (location (pos m) cen s o x) L} := by
  have cont : Continuous (location (pos m) cen s o) := continuous_pi (fun j=>by
    cases j with
    | inl j => exact continuous_const
    | inr j => cases j with
      | inl i => change Continuous (fun z : (Fin m→Point) × Point => cen i+s i • z.1 i); fun_prop
      | inr _ => exact continuous_const.add continuous_snd)
  exact (HullEvents.labels_event L).preimage cont.measurable

theorem split_preserving (m : ℕ) :
    MeasurePreserving (split (m:=m)) (Measure.pi (fun _ : Lab m => standardPair))
      ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair) := by
  have e1 := measurePreserving_sumPiEquivProdPi (X := fun _ : Lab m => Point)
    (fun _ : Lab m => standardPair)
  have p2 : MeasurePreserving (Prod.snd : (Anchor m→Point) × (Fin m ⊕ Unit→Point) → _)
      ((Measure.pi (fun _ : Anchor m => standardPair)).prod
        (Measure.pi (fun _ : Fin m ⊕ Unit => standardPair)))
      (Measure.pi (fun _ : Fin m ⊕ Unit => standardPair)) := measurePreserving_snd
  have e2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin m ⊕ Unit => Point)
    (fun _ : Fin m ⊕ Unit => standardPair)
  have u := measurePreserving_funUnique standardPair Unit
  have pm := (MeasurePreserving.id (Measure.pi (fun _ : Fin m => standardPair))).prod u
  have all := pm.comp (e2.comp (p2.comp e1))
  have eq : (split (m:=m)) = Prod.map id (MeasurableEquiv.funUnique Unit Point) ∘
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit => Point)) ∘
        (Prod.snd ∘ (MeasurableEquiv.sumPiEquivProdPi (fun _ : Lab m => Point)))) := by
    funext z; rfl
  rw [eq]
  exact all

theorem event_split {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (E : (Lab m→Point) → Prop) :
    {z | E (site (centres cen o) (scales s) z)} =
      split ⁻¹' {x | E (location (pos m) cen s o x)} := by
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,site_split]

theorem fixed_prob {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point) (L : Finset (Lab m)) :
    prob (centres cen o) (scales s) L =
      ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
        {x | labelsAre (location (pos m) cen s o x) L} := by
  unfold prob
  rw [event_split cen s o (fun p => labelsAre p L)]
  exact (split_preserving m).measureReal_preimage (labels_meas cen s o L).nullMeasurableSet

theorem fixed_event {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (E : (Lab m→Point) → Prop) (hE : MeasurableSet {x | E (location (pos m) cen s o x)}) :
    (Measure.pi (fun _ : Lab m => standardPair)).real {z | E (site (centres cen o) (scales s) z)} =
      ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
        {x | E (location (pos m) cen s o x)} := by
  rw [event_split cen s o E]
  exact (split_preserving m).measureReal_preimage hE.nullMeasurableSet

theorem fixed_label {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (S : Finset (Fin m)) :
    prob (centres cen o) (scales s) (target S) =
      ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
        (labelEvent (pos m) cen s o S) :=
  fixed_prob cen s o (target S)

theorem fixed_other {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point) :
    (Measure.pi (fun _ : Lab m => standardPair)).real
        {z | noncanonical (site (centres cen o) (scales s) z)} =
      ((Measure.pi (fun _ : Fin m => standardPair)).prod standardPair).real
        (HullNoncanonical.other cen s o) := by
  have meas : MeasurableSet (HullNoncanonical.other cen s o) := by
    unfold HullNoncanonical.other
    exact (MeasurableSet.iUnion fun S => labels_meas cen s o (target S)).compl
  have eq : {z | noncanonical (site (centres cen o) (scales s) z)} =
      split ⁻¹' HullNoncanonical.other cen s o := by
    ext z
    change (∀ S : Finset (Fin m),¬labelsAre (site (centres cen o) (scales s) z) (target S)) ↔
      split z ∉ ⋃ S,labelEvent (pos m) cen s o S
    rw [site_split,Set.mem_iUnion,not_exists]
    rfl
  rw [eq]
  exact (split_preserving m).measureReal_preimage meas.nullMeasurableSet

theorem positive_scale {m : ℕ} (s : Fin m→ℝ) (hs : ∀ i,s i ≠ 0) (τ : ℝ) :
    (fun j => positiveScale (scales s j) τ) = jittered s τ := by
  funext j
  rcases j with v | i | u
  · simp [positiveScale,scales,jittered]
  · simp [positiveScale,scales,jittered,hs i]
  · simp [positiveScale,scales,jittered]

theorem anchor_boxed {m V : ℕ} (hV : 20*(m+1)^2 ≤ V) (v : Anchor m) : boxed (pos m v) V := by
  have hV' : 20*((m:ℝ)+1)^2 ≤ V := by exact_mod_cast hV
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rcases v with j | b
  · have hj : (j:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have a1 : 0 ≤ (j:ℝ)*(m-j) := mul_nonneg j0 (by linarith)
    have a2 : (j:ℝ)*(m-j) ≤ m*m := mul_le_mul hj (by linarith) (by linarith) hm
    refine ⟨?_,?_⟩ <;> simp only [pos,lower] <;> rw [abs_le] <;> constructor <;> nlinarith
  · cases b <;> refine ⟨?_,?_⟩ <;> simp only [pos,upperLeft,upperRight] <;> rw [abs_le] <;>
      constructor <;> nlinarith

theorem probe_boxed {m V : ℕ} (hV : 20*(m+1)^2 ≤ V) :
    boxed ((10*(m:ℝ),10*(m:ℝ)^2):Point) V := by
  have hV' : 20*((m:ℝ)+1)^2 ≤ V := by exact_mod_cast hV
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_,?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem candidate_boxed {m V : ℕ} (hV : 20*(m+1)^2 ≤ V) {i : ℕ} (hi : i < m) {c : Point}
    (h1 : |c.1-(middle m i).1| ≤ 1) (h2 : |c.2-(middle m i).2| ≤ 1) : boxed c V := by
  have hV' : 20*((m:ℝ)+1)^2 ≤ V := by exact_mod_cast hV
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have a1 : 0 ≤ (i:ℝ)*(m-i) := mul_nonneg i0 (by linarith)
  have a2 : (i:ℝ)*(m-i) ≤ m*m := mul_le_mul (by linarith) (by linarith) (by linarith) hm
  have b1 : 0 ≤ ((i:ℝ)+1)*(m-(i+1)) := mul_nonneg (by linarith) (by linarith)
  have b2 : ((i:ℝ)+1)*(m-(i+1)) ≤ m*m := mul_le_mul (by linarith) (by linarith) (by linarith) hm
  have e1 : (middle m i).1 = 10*(2*(i:ℝ)+1) := by
    simp only [middle,lower,Prod.fst_add,Prod.smul_fst,smul_eq_mul]; push_cast; ring
  have e2 : (middle m i).2 = 10*((i:ℝ)*(i-m))+10*(((i:ℝ)+1)*((i:ℝ)+1-m)) := by
    simp only [middle,lower,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨l1,u1⟩ := abs_le.mp h1
  obtain ⟨l2,u2⟩ := abs_le.mp h2
  refine ⟨?_,?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem jitter_change {m : ℕ} (hm : 0<m) (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (V t h : ℕ) {β : ℝ} (positive : ∀ i,0<s i) (cap : ∀ i,s i ≤ 1)
    (low : ∀ i,1/(2:ℝ)^t ≤ s i) (err : 1/(2:ℝ)^h ≤ β) (small : β ≤ 1)
    (box : ∀ j,boxed (centres cen o j) V) :
    let τ := HullJitterBits.jitter V t h (2*m+4)
    0 < τ ∧ τ ≤ 1 ∧ (Measure.pi (fun _ : Lab m => standardPair)).real
      (changed (centres cen o) (scales s) (τ:ℝ)) < β := by
  have one : (1:ℝ)/2^t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have zero (j : Lab m) (hj : scales s j = 0) : ∃ v,j = .inl v := by
    rcases j with v | i | u
    · exact ⟨v,rfl⟩
    · exact absurd hj (positive i).ne'
    · exact absurd hj one_ne_zero
  have scale (j : Lab m) : scales s j = 0 ∨ 1/(2:ℝ)^t ≤ scales s j := by
    rcases j with v | i | u
    · exact Or.inl rfl
    · exact Or.inr (low i)
    · exact Or.inr one
  have capped (j : Lab m) : scales s j ≤ 1 := by
    rcases j with v | i | u
    · change (0:ℝ) ≤ 1; norm_num
    · exact cap i
    · exact le_rfl
  have separate (i j : Lab m) (ne : i ≠ j) (hi : scales s i = 0) (hj : scales s j = 0) :
      1 ≤ sqDist (centres cen o i) (centres cen o j) := by
    obtain ⟨v,rfl⟩ := zero i hi
    obtain ⟨w,rfl⟩ := zero j hj
    exact HullAnchorMargins.pair hm v w (fun e => ne (congrArg Sum.inl e))
  have anchors (i j l : Lab m) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (hi : scales s i = 0)
      (hj : scales s j = 0) (hl : scales s l = 0) :
      1 ≤ |orient (centres cen o i) (centres cen o j) (centres cen o l)| := by
    obtain ⟨v,rfl⟩ := zero i hi
    obtain ⟨w,rfl⟩ := zero j hj
    obtain ⟨u,rfl⟩ := zero l hl
    exact HullAnchorMargins.triple hm v w u (fun e => ij (congrArg Sum.inl e))
      (fun e => il (congrArg Sum.inl e)) (fun e => jl (congrArg Sum.inl e))
  have r := HullJitterBits.replace (centres cen o) (scales s) V t h
    (by rw [card_lab]; omega) (s₀ := 1/(2:ℝ)^t) le_rfl err small one scale capped box
    separate anchors
  rw [card_lab] at r
  exact r

theorem jitter_close {m : ℕ} (hm : 0<m) (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (V t h : ℕ) {β : ℝ} (positive : ∀ i,0<s i) (cap : ∀ i,s i ≤ 1)
    (low : ∀ i,1/(2:ℝ)^t ≤ s i) (err : 1/(2:ℝ)^h ≤ β) (small : β ≤ 1)
    (box : ∀ j,boxed (centres cen o j) V) (E : (Lab m→Point) → Prop)
    (stable : ∀ p q : Lab m→Point,(∀ j,vertex p j ↔ vertex q j) → (E p ↔ E q)) :
    let τ : ℝ := HullJitterBits.jitter V t h (2*m+4)
    |(Measure.pi (fun _ : Lab m => standardPair)).real
        {z | E (site (centres cen o) (jittered s τ) z)}-
      (Measure.pi (fun _ : Lab m => standardPair)).real
        {z | E (site (centres cen o) (scales s) z)}| < β := by
  intro τ
  obtain ⟨_,_,lt⟩ := jitter_change hm cen s o V t h positive cap low err small box
  have pos := positive_scale s (fun i => (positive i).ne') τ
  refine lt_of_le_of_lt (probability_error (centres cen o) (scales s) τ _ _ ?_) lt
  intro z hz
  have same (j : Lab m) : vertex (site (centres cen o) (jittered s τ) z) j ↔
      vertex (site (centres cen o) (scales s) z) j := by
    by_contra hne
    apply hz
    refine ⟨j,fun hj => hne ?_⟩
    rw [← pos]
    exact hj.symm
  exact stable _ _ same

theorem jitter_label {m : ℕ} (hm : 0<m) (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (V t h : ℕ) {β : ℝ} (positive : ∀ i,0<s i) (cap : ∀ i,s i ≤ 1)
    (low : ∀ i,1/(2:ℝ)^t ≤ s i) (err : 1/(2:ℝ)^h ≤ β) (small : β ≤ 1)
    (box : ∀ j,boxed (centres cen o j) V) (L : Finset (Lab m)) :
    |prob (centres cen o) (jittered s (HullJitterBits.jitter V t h (2*m+4))) L-
      prob (centres cen o) (scales s) L| < β :=
  jitter_close hm cen s o V t h positive cap low err small box (fun p => labelsAre p L)
    (fun _ _ e => forall_congr' fun j => iff_congr Iff.rfl (e j))

theorem jitter_other {m : ℕ} (hm : 0<m) (cen : Fin m→Point) (s : Fin m→ℝ) (o : Point)
    (V t h : ℕ) {β : ℝ} (positive : ∀ i,0<s i) (cap : ∀ i,s i ≤ 1)
    (low : ∀ i,1/(2:ℝ)^t ≤ s i) (err : 1/(2:ℝ)^h ≤ β) (small : β ≤ 1)
    (box : ∀ j,boxed (centres cen o j) V) :
    |(Measure.pi (fun _ : Lab m => standardPair)).real {z | noncanonical
        (site (centres cen o) (jittered s (HullJitterBits.jitter V t h (2*m+4))) z)}-
      (Measure.pi (fun _ : Lab m => standardPair)).real
        {z | noncanonical (site (centres cen o) (scales s) z)}| < β :=
  jitter_close hm cen s o V t h positive cap low err small box noncanonical
    (fun _ _ e => forall_congr' fun _ => not_congr (forall_congr' fun j => iff_congr Iff.rfl (e j)))

theorem single_le_other {m : ℕ} (c : Lab m→Point) (σ : Lab m→ℝ) {L : Finset (Lab m)}
    (hL : ∀ S : Finset (Fin m),target S ≠ L) :
    prob c σ L ≤ (Measure.pi (fun _ : Lab m => standardPair)).real
      {z | noncanonical (site c σ z)} := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz S hS
  apply hL S
  ext j
  exact (hS j).trans (hz j).symm

end MostLikelyDelaunay.HullBudgetJitter
