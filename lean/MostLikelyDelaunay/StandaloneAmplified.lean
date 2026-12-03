-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ProbSemantic
import MostLikelyDelaunay.StandaloneLayout
import MostLikelyDelaunay.StandaloneDisks

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MostLikelyDelaunay.StandaloneAmplified

open GridEdgeListProducer GridSparseLabels SingleConstruction GeomTable GeomTemplate
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder

attribute [local irreducible] GeomTable.table RepeatedGuard.sigma GridSparseLabels.names

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) :=
  Classical.decPred _

abbrev Site (raw : List Arc) (code : ℕ) := Label (GeomTable.sites raw code)

variable {raw : List Arc} (A : Template raw)

noncomputable def signs (code : ℕ) (b : Block code) (x : Site raw code → ℂ) : Cells A.D → Bool :=
  Mode.linear A.contacts t u (fun b => (field b:ℝ)) (label A) b x

def nearTie (code : ℕ) (τ : ℚ) : Set (Site raw code → ℂ) :=
  {x | ∃ b q, |GeometryFieldSigns.score A.contacts (@t code) u field (label A) b x q| ≤ (τ:ℝ)}

noncomputable def world (code s : ℕ) (τ : ℚ) (x : Site raw code → ℂ) : Site raw code → Point :=
  Mode.design (RepeatedGuard.cent A code s τ) (RepeatedGuard.sigma raw code s τ) x

noncomputable def output (code s : ℕ) (τ : ℚ) (x : Site raw code → ℂ) :
    Finset (Finset (Site raw code)) :=
  labelledTriangles (world A code s τ x) Finset.univ

noncomputable def readFrom {code : ℕ} (T : Finset (Finset (Site raw code))) (b : Block code)
    (q : Cells A.D) : Option Bool :=
  cellSign (faceTable T (fun j => (chart A b j).vertex) (fun _ => false) q)

noncomputable def unread {code : ℕ} (T : Finset (Finset (Site raw code))) (I : Finset (Site raw code))
    (b : Block code) : ℕ :=
  (ObservationMask.missing I (CellReading.support (chart A)) (readFrom A T) b).card

noncomputable def readSigns {code : ℕ} (T : Finset (Finset (Site raw code))) (b : Block code) :
    Cells A.D → Bool :=
  ObservationMask.value (readFrom A T) b

private theorem each (code : ℕ) (b : Block code) : Function.Injective (label A b) := by
  intro p q e
  have eq : (⟨b,p⟩ : Σ _ : Block code, Slots A.D) = ⟨b,q⟩ := distinct A code e
  exact congrArg Sigma.snd eq

theorem signs_law (code : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) :
    (∀ b, Measurable (signs A code b)) ∧
      iIndepFun (signs A code) (Measure.pi (fun _ : Site raw code => ν)) := by
  let g (b : Block code) := CycleMarginals.flatten
    (NonconstantBlock.fieldCycles (cycle A.D (t b)) (marked A.D A.contacts) (-((field b:ℚ):ℝ)))
  let h (b : Block code) := bridges A.D A.contacts (u b)
  let proj (b : Block code) a (z : ℂ) := inner ℝ (directionAt A.D (t b) (u b) a) z
  have laws b a : MeasurePreserving (proj b a) ν μ := law _ (direction_unit ..)
  have one b := SiteProjection.state_law ν μ (label A b) (each A code b) (proj b) (laws b)
  exact ⟨fun b => (Pattern.measurable_readout (g b) (h b)).comp (one b).measurable,
    SiteProjection.independent_readouts ν μ (label A) (distinct A code) proj laws g h⟩

theorem signs_mass (code : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (b : Block code) (z : Cells A.D → Bool) :
    (Measure.pi (fun _ : Site raw code => ν)).real (signs A code b ⁻¹' {z}) =
      BlockModes.mass μ (NonconstantBlock.fieldCycles (cycle A.D (t b)) (marked A.D A.contacts)
        (-((field b:ℚ):ℝ))) (bridges A.D A.contacts (u b)) z :=
  SiteProjection.pattern_probability ν μ _ (each A code b) _
    (fun a => law _ (direction_unit A.D (t b) (u b) a)) _ _ z

theorem observed_eq (code s : ℕ) (τ : ℚ) :
    Reduction.observed
      (fun i => GenericCentres.rescale (RepeatedGuard.sigma raw code s τ) (RepeatedGuard.cent A code s τ i)) =
      output A code s τ := by
  funext x
  unfold Reduction.observed
  have pts : (fun i => (((GenericCentres.rescale (RepeatedGuard.sigma raw code s τ)
      (RepeatedGuard.cent A code s τ i)).1:ℝ)+(x i).re,
      ((GenericCentres.rescale (RepeatedGuard.sigma raw code s τ) (RepeatedGuard.cent A code s τ i)).2:ℝ)+
        (x i).im)) =
      Mode.unitSite (RepeatedGuard.cent A code s τ) (RepeatedGuard.sigma raw code s τ) x := by
    funext i
    simp only [GenericCentres.rescale,Mode.unitSite,Rat.cast_div]
  rw [pts]
  exact UnitScale.unit_faces (RepeatedGuard.positive raw code s τ) (RepeatedGuard.cent A code s τ)
    (fun i => ((x i).re,(x i).im))

theorem reading {code s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) (x : Site raw code → ℂ)
    (hx : x ∉ nearTie A code τ) (b : Block code) (q : Cells A.D)
    (ok : ∀ i ∈ CellReading.support (chart A) b q, x i ∉ SingleSchedule.large s) :
    (∀ z, cellSign (faceTable (output A code s τ x) (fun j => (chart A b j).vertex) (fun _ => false) q) =
        some z → signs A code b x q = z) ∧
    (cellSign (faceTable (output A code s τ x) (fun j => (chart A b j).vertex) (fun _ => false) q) = none →
      ∃ i, x i ∈ SingleSchedule.large s ∧
        LatticePacking.reaches (world A code s τ x i) (cell A b q).pos) := by
  classical
  have small (i : Fin 4) : ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s :=
    le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have gap : (τ:ℝ) < |GeometryFieldSigns.score A.contacts t u field (label A) b x q| :=
    lt_of_not_ge fun near => hx ⟨b,q,near⟩
  have tr := RepeatedGuard.tested A ht one x b q small gap
  obtain ⟨h,a,z,bound⟩ := RepeatedGuard.metric A ht one x b q small
  let S := Finset.univ.filter (fun i => x i ∉ SingleSchedule.large s)
  have keep := RepeatedGuard.keep A ht one (fun i : S => i.val) x
    (fun i => le_of_not_gt (Finset.mem_filter.mp i.property).2)
  have ob := GeometryObservation.observe (chart A b q) (valid_cell A b q) (world A code s τ x) S
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)
    keep a z bound tr.1
  refine ⟨fun z hz => tr.2.trans (ob.1 z hz).symm,fun hnone => ?_⟩
  obtain ⟨i,hi,hnear⟩ := ob.2 hnone
  exact ⟨i,by simpa [S] using hi,hnear⟩

theorem repeated_local_disks {code s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) (x : Site raw code → ℂ)
    (b : Block code) (q : Cells A.D) (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s) :
    let W := world A code s τ x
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
  obtain ⟨h,a,z,bound⟩ := RepeatedGuard.metric A ht one x b q nonlarge
  have keep := RepeatedGuard.keep A ht one (fun i : S => i.val) x
    (fun i => (Finset.mem_filter.mp i.property).2)
  have mem (i : Fin 4) : v i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonlarge i⟩
  obtain ⟨disks,faces⟩ := StandaloneDisks.local_disks (chart A b q) (valid_cell A b q) W S mem
    keep a z bound
  refine ⟨disks,fun hn => ⟨(faces hn).1,fun side miss => ?_⟩⟩
  obtain ⟨i,hi,close⟩ := (faces hn).2 side miss
  exact ⟨i,lt_of_not_ge fun le => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩),close⟩

theorem repeated_block_product_bound {code s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (T : Finset (Finset (Site raw code))) (I : Finset (Site raw code)) :
    let ρ := Measure.pi (fun _ : Site raw code => ν)
    let event := {x | output A code s τ x = T ∧ x ∉ nearTie A code τ ∧ ∀ i, (i ∈ I ↔ (2:ℝ)^s < ‖x i‖)}
    ρ.real event ≤ (16 * ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => unread A T I b = 0),
            ρ.real (signs A code b ⁻¹' {readSigns A T b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < unread A T I b),
            StandaloneLayout.peak ρ (signs A code) b) ∧
      (event.Nonempty → (Finset.univ.filter (fun b => 0 < unread A T I b)).card ≤ 2 * I.card) := by
  obtain ⟨hf,ind⟩ := signs_law A code ν μ law
  have mask := CellReading.mask (chart A) (injective A code) (separation A code)
  exact StandaloneLayout.block_product ν 0 (SingleSchedule.large s)
    (measurableSet_lt measurable_const continuous_norm.measurable) (signs A code) hf ind
    (CellReading.support (chart A))
    (Probability.locality A.D A.contacts t u (p raw code) (c raw code) (base A) (ready A) (chart A) _)
    mask.1 mask.2 (fun w => (cell A w.1 w.2).pos) (injective A code) (separation A code)
    (world A code s τ) (output A code s τ) (fun b j => (chart A b j).vertex) (fun _ _ => false)
    (nearTie A code τ) (fun x hx b j ok z hz => (reading A ht one x hx b j ok).1 z hz)
    (fun x hx b j ok hz => (reading A ht one x hx b j ok).2 hz) T I

theorem near_tie (code : ℕ) {τ : ℚ} (hτ : 0 ≤ τ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) :
    (Measure.pi (fun _ : Site raw code => ν)).real (nearTie A code τ) ≤
      2 * Lg * (GeomSize.count A code : ℝ) * τ := by
  have upper := NearTie.transported (Measure.pi (fun _ : Site raw code => ν)) μ
    (fun _ : Block code => BlockLaw.sharedLaw (ι := Sigma (Id A.D)) μ) hLg dom
    (show 0 ≤ (τ:ℝ) by exact_mod_cast hτ)
    (fun b => CycleMarginals.flatten
      (NonconstantBlock.fieldCycles (cycle A.D (t b)) (marked A.D A.contacts) (-((field b:ℚ):ℝ))))
    (fun b => bridges A.D A.contacts (u b))
    (fun b => SiteProjection.state (label A b) (fun a z => inner ℝ (directionAt A.D (t b) (u b) a) z))
    (fun b => SiteProjection.state_law ν μ _ (each A code b) _
      (fun a => law _ (direction_unit A.D (t b) (u b) a)))
  have counts : (∑ _b : Block code, Fintype.card (Cells A.D)) = GeomSize.count A code := by
    simp [GeomSize.count,Fintype.card_sigma]
  exact upper.trans_eq (by rw [counts])

def exceptional (code s : ℕ) (τ : ℚ) : Set (Site raw code → ℂ) :=
  nearTie A code τ ∪ {x | ¬ StabilityFaces.NoCollinear (world A code s τ x)}

theorem exceptional_bound (code s : ℕ) {τ : ℚ} (hτ : 0 ≤ τ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) (ac : ν ≪ volume)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) :
    (Measure.pi (fun _ : Site raw code => ν)).real (exceptional A code s τ) ≤
      2 * Lg * (GeomSize.count A code : ℝ) * τ := by
  have gen := StabilityGeneric.no_collinear ν ac
    (fun i => GridCurves.realPoint (RepeatedGuard.cent A code s τ i))
    (s := ((RepeatedGuard.sigma raw code s τ : ℚ) : ℝ))
    (by exact_mod_cast (RepeatedGuard.positive raw code s τ).ne')
  rw [ae_iff] at gen
  have e : exceptional A code s τ = nearTie A code τ ∪ {w | ¬ StabilityFaces.NoCollinear
      (fun i => StabilityGeneric.point (GridCurves.realPoint (RepeatedGuard.cent A code s τ i))
        ((RepeatedGuard.sigma raw code s τ : ℚ) : ℝ) (w i))} := rfl
  rw [e,FaceTransfer.null_exception _ _ _ gen]
  exact near_tie A code hτ ν μ law hLg dom

end MostLikelyDelaunay.StandaloneAmplified
