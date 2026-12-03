-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.SingleGuard
import MostLikelyDelaunay.StandaloneLayout
import MostLikelyDelaunay.StandaloneDisks

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MostLikelyDelaunay.StandaloneConstruction

open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder

attribute [local irreducible] Enumerated.table SingleGuard.sigma GridSparseLabels.names

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) :=
  Classical.decPred _

abbrev Site (raw : List Arc) (cap : ℕ) := Label (Enumerated.sites raw cap)

variable {raw : List Arc} (A : Template raw)

noncomputable def signs (cap : ℕ) (b : Block cap) (x : Site raw cap → ℂ) : Cells A.D → Bool :=
  Mode.linear A.contacts t u (fun b => (field b:ℝ)) (label A) b x

def nearTie (cap : ℕ) (τ : ℚ) : Set (Site raw cap → ℂ) :=
  {x | ∃ b q, |GeometryFieldSigns.score A.contacts (@t cap) u field (label A) b x q| ≤ (τ:ℝ)}

noncomputable def world (cap s : ℕ) (τ : ℚ) (x : Site raw cap → ℂ) : Site raw cap → Point :=
  Mode.design (SingleGuard.cent A cap s τ) (SingleGuard.sigma raw cap s τ) x

noncomputable def output (cap s : ℕ) (τ : ℚ) (x : Site raw cap → ℂ) : Finset (Finset (Site raw cap)) :=
  labelledTriangles (world A cap s τ x) Finset.univ

noncomputable def readFrom {cap : ℕ} (T : Finset (Finset (Site raw cap))) (b : Block cap)
    (q : Cells A.D) : Option Bool :=
  cellSign (faceTable T (fun j => (chart A b j).vertex) (fun _ => false) q)

noncomputable def unread {cap : ℕ} (T : Finset (Finset (Site raw cap))) (I : Finset (Site raw cap))
    (b : Block cap) : ℕ :=
  (ObservationMask.missing I (CellReading.support (chart A)) (readFrom A T) b).card

noncomputable def readSigns {cap : ℕ} (T : Finset (Finset (Site raw cap))) (b : Block cap) :
    Cells A.D → Bool :=
  ObservationMask.value (readFrom A T) b

theorem signs_law (cap : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) :
    (∀ b, Measurable (signs A cap b)) ∧
      iIndepFun (signs A cap) (Measure.pi (fun _ : Site raw cap => ν)) := by
  let g (b : Block cap) := CycleMarginals.flatten
    (NonconstantBlock.fieldCycles (cycle A.D (t b)) (marked A.D A.contacts) (-((field b:ℚ):ℝ)))
  let h (b : Block cap) := bridges A.D A.contacts (u b)
  let proj (b : Block cap) a (z : ℂ) := inner ℝ (directionAt A.D (t b) (u b) a) z
  have laws b a : MeasurePreserving (proj b a) ν μ := law _ (direction_unit ..)
  have each (b : Block cap) : Function.Injective (label A b) := by
    intro p q e
    have eq : (⟨b,p⟩ : Σ _ : Block cap, Slots A.D) = ⟨b,q⟩ := distinct A cap e
    exact congrArg Sigma.snd eq
  have one b := SiteProjection.state_law ν μ (label A b) (each b) (proj b) (laws b)
  exact ⟨fun b => (Pattern.measurable_readout (g b) (h b)).comp (one b).measurable,
    SiteProjection.independent_readouts ν μ (label A) (distinct A cap) proj laws g h⟩

theorem signs_mass (cap : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (b : Block cap) (z : Cells A.D → Bool) :
    (Measure.pi (fun _ : Site raw cap => ν)).real (signs A cap b ⁻¹' {z}) =
      BlockModes.mass μ (NonconstantBlock.fieldCycles (cycle A.D (t b)) (marked A.D A.contacts)
        (-((field b:ℚ):ℝ))) (bridges A.D A.contacts (u b)) z := by
  have each : Function.Injective (label A b) := by
    intro p q e
    have eq : (⟨b,p⟩ : Σ _ : Block cap, Slots A.D) = ⟨b,q⟩ := distinct A cap e
    exact congrArg Sigma.snd eq
  exact SiteProjection.pattern_probability ν μ _ each _ (fun a => law _ (direction_unit ..)) _ _ z

theorem observed_eq (cap s : ℕ) (τ : ℚ) :
    Reduction.observed
      (fun i => GenericCentres.rescale (SingleGuard.sigma raw cap s τ) (SingleGuard.cent A cap s τ i)) =
      output A cap s τ := by
  funext x
  unfold Reduction.observed
  have pts : (fun i => (((GenericCentres.rescale (SingleGuard.sigma raw cap s τ)
      (SingleGuard.cent A cap s τ i)).1:ℝ)+(x i).re,
      ((GenericCentres.rescale (SingleGuard.sigma raw cap s τ) (SingleGuard.cent A cap s τ i)).2:ℝ)+
        (x i).im)) =
      Mode.unitSite (SingleGuard.cent A cap s τ) (SingleGuard.sigma raw cap s τ) x := by
    funext i
    simp only [GenericCentres.rescale,Mode.unitSite,Rat.cast_div]
  rw [pts]
  exact UnitScale.unit_faces (SingleGuard.positive raw cap s τ) (SingleGuard.cent A cap s τ)
    (fun i => ((x i).re,(x i).im))

theorem reading {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) (x : Site raw cap → ℂ)
    (hx : x ∉ nearTie A cap τ) (b : Block cap) (q : Cells A.D)
    (ok : ∀ i ∈ CellReading.support (chart A) b q, x i ∉ SingleSchedule.large s) :
    (∀ z, cellSign (faceTable (output A cap s τ x) (fun j => (chart A b j).vertex) (fun _ => false) q) =
        some z → signs A cap b x q = z) ∧
    (cellSign (faceTable (output A cap s τ x) (fun j => (chart A b j).vertex) (fun _ => false) q) = none →
      ∃ i, x i ∈ SingleSchedule.large s ∧
        LatticePacking.reaches (world A cap s τ x i) (cell A b q).pos) := by
  classical
  have small (i : Fin 4) : ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s :=
    le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have gap : (τ:ℝ) < |GeometryFieldSigns.score A.contacts t u field (label A) b x q| :=
    lt_of_not_ge fun near => hx ⟨b,q,near⟩
  have tr := SingleGuard.tested A ht one x b q small gap
  obtain ⟨h,a,z,bound⟩ := SingleGuard.metric A ht one x b q small
  let S := Finset.univ.filter (fun i => x i ∉ SingleSchedule.large s)
  have keep := SingleGuard.keep A ht one (fun i : S => i.val) x
    (fun i => le_of_not_gt (Finset.mem_filter.mp i.property).2)
  have ob := GeometryObservation.observe (chart A b q) (valid_cell A b q) (world A cap s τ x) S
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)
    keep a z bound tr.1
  refine ⟨fun z hz => tr.2.trans (ob.1 z hz).symm,fun hnone => ?_⟩
  obtain ⟨i,hi,hnear⟩ := ob.2 hnone
  exact ⟨i,by simpa [S] using hi,hnear⟩

theorem construction_local_disks {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) (x : Site raw cap → ℂ)
    (b : Block cap) (q : Cells A.D) (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s) :
    let W := world A cap s τ x
    let S := Finset.univ.filter (fun i => ‖x i‖ ≤ (2:ℝ)^s)
    let o := LatticePacking.centre (cell A b q).pos
    let v := (chart A b q).vertex
    (∀ a₁ a₂ a₃ : Fin 4, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → ∀ (z : Point) (R₂ : ℝ),
      LocalCircumdisk.sqdist (W (v a₁)) z = R₂ → LocalCircumdisk.sqdist (W (v a₂)) z = R₂ →
      LocalCircumdisk.sqdist (W (v a₃)) z = R₂ →
      ∀ y, LocalCircumdisk.sqdist y z ≤ R₂ → LocalCircumdisk.sqdist y o < (11/10:ℝ)^2) ∧
    (incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3)) ≠ 0 →
      (∀ diag side, labelledFace v diag side ∈ labelledTriangles W S ↔
        diag = StandaloneDisks.selected (cell A b q) (fun i => W (v i))) ∧
      (∀ side, labelledFace v (StandaloneDisks.selected (cell A b q) (fun i => W (v i))) side ∉
          labelledTriangles W Finset.univ →
        ∃ i, (2:ℝ)^s < ‖x i‖ ∧ LocalCircumdisk.sqdist (W i) o < (11/10:ℝ)^2)) := by
  intro W S o v
  obtain ⟨h,a,z,bound⟩ := SingleGuard.metric A ht one x b q nonlarge
  have keep := SingleGuard.keep A ht one (fun i : S => i.val) x
    (fun i => (Finset.mem_filter.mp i.property).2)
  have mem (i : Fin 4) : v i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonlarge i⟩
  obtain ⟨disks,faces⟩ := StandaloneDisks.local_disks (chart A b q) (valid_cell A b q) W S mem
    keep a z bound
  refine ⟨disks,fun hn => ⟨(faces hn).1,fun side miss => ?_⟩⟩
  obtain ⟨i,hi,close⟩ := (faces hn).2 side miss
  exact ⟨i,lt_of_not_ge fun le => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩),close⟩

theorem generic_of_gap {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) (x : Site raw cap → ℂ)
    (hx : x ∉ nearTie A cap τ) (b : Block cap) (q : Cells A.D)
    (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s) :
    let W := world A cap s τ x
    let v := (chart A b q).vertex
    incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3)) ≠ 0 ∧
      signs A cap b x q = !StandaloneDisks.selected (cell A b q) (fun i => W (v i)) := by
  intro W v
  have gap : (τ:ℝ) < |GeometryFieldSigns.score A.contacts t u field (label A) b x q| :=
    lt_of_not_ge fun near => hx ⟨b,q,near⟩
  obtain ⟨nz,eq⟩ := SingleGuard.tested A ht one x b q nonlarge gap
  have nz' : incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3)) ≠ 0 := nz
  have eq' : signs A cap b x q = decide (0 < -GeometryArea.hand (cell A b q) *
      incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3))) := eq
  refine ⟨nz',?_⟩
  rw [eq']
  have hz : -GeometryArea.hand (cell A b q) * incircle (W (v 0)) (W (v 1)) (W (v 2)) (W (v 3)) ≠ 0 :=
    mul_ne_zero (by rcases GeometryArea.hand_cases (cell A b q) with e|e <;> rw [e] <;> norm_num) nz'
  have key : ∀ y : ℝ, y ≠ 0 → decide (0 < y) = !decide (y < 0) := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h|h
    · rw [decide_eq_false h.not_gt,decide_eq_true h]; rfl
    · rw [decide_eq_true h,decide_eq_false h.not_gt]; rfl
  exact key _ hz

theorem construction_block_product_bound {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (T : Finset (Finset (Site raw cap))) (I : Finset (Site raw cap)) :
    let ρ := Measure.pi (fun _ : Site raw cap => ν)
    let event := {x | output A cap s τ x = T ∧ x ∉ nearTie A cap τ ∧ ∀ i, (i ∈ I ↔ (2:ℝ)^s < ‖x i‖)}
    ρ.real event ≤ (16 * ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => unread A T I b = 0),
            ρ.real (signs A cap b ⁻¹' {readSigns A T b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < unread A T I b),
            StandaloneLayout.peak ρ (signs A cap) b) ∧
      (event.Nonempty → (Finset.univ.filter (fun b => 0 < unread A T I b)).card ≤ 2 * I.card) := by
  obtain ⟨hf,ind⟩ := signs_law A cap ν μ law
  have mask := CellReading.mask (chart A) (injective A cap) (separation A cap)
  exact StandaloneLayout.block_product ν 0 (SingleSchedule.large s)
    (measurableSet_lt measurable_const continuous_norm.measurable) (signs A cap) hf ind
    (CellReading.support (chart A))
    (Probability.locality A.D A.contacts t u (p raw cap) (c raw cap) (base A) (ready A) (chart A) _)
    mask.1 mask.2 (fun w => (cell A w.1 w.2).pos) (injective A cap) (separation A cap)
    (world A cap s τ) (output A cap s τ) (fun b j => (chart A b j).vertex) (fun _ _ => false)
    (nearTie A cap τ) (fun x hx b j ok z hz => (reading A ht one x hx b j ok).1 z hz)
    (fun x hx b j ok hz => (reading A ht one x hx b j ok).2 hz) T I

theorem near_tie (cap : ℕ) {τ : ℚ} (hτ : 0 ≤ τ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) :
    (Measure.pi (fun _ : Site raw cap => ν)).real (nearTie A cap τ) ≤
      2 * Lg * (SingleSchedule.count A cap : ℝ) * τ := by
  have each (b : Block cap) : Function.Injective (label A b) := by
    intro p q e
    have eq : (⟨b,p⟩ : Σ _ : Block cap, Slots A.D) = ⟨b,q⟩ := distinct A cap e
    exact congrArg Sigma.snd eq
  have upper := NearTie.transported (Measure.pi (fun _ : Site raw cap => ν)) μ
    (fun _ : Block cap => BlockLaw.sharedLaw (ι := Sigma (Id A.D)) μ) hLg dom
    (show 0 ≤ (τ:ℝ) by exact_mod_cast hτ)
    (fun b => CycleMarginals.flatten
      (NonconstantBlock.fieldCycles (cycle A.D (t b)) (marked A.D A.contacts) (-((field b:ℚ):ℝ))))
    (fun b => bridges A.D A.contacts (u b))
    (fun b => SiteProjection.state (label A b) (fun a z => inner ℝ (directionAt A.D (t b) (u b) a) z))
    (fun b => SiteProjection.state_law ν μ _ (each b) _ (fun a => law _ (direction_unit A.D (t b) (u b) a)))
  have counts : (∑ _b : Block cap, Fintype.card (Cells A.D)) = SingleSchedule.count A cap := by
    simp [SingleSchedule.count,Fintype.card_sigma]
  exact upper.trans_eq (by rw [counts])

end MostLikelyDelaunay.StandaloneConstruction
