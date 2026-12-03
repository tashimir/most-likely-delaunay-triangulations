-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.StandaloneConstruction

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MostLikelyDelaunay.DisksRational

open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder
open StandaloneConstruction

attribute [local irreducible] Enumerated.table SingleGuard.sigma GridSparseLabels.names

noncomputable local instance {α : Type*} (L : Set ℂ) (x : α → ℂ) : DecidablePred (fun i => x i∉L) :=
  Classical.decPred _

def exponent (R : ℚ) : ℕ := Nat.clog 2 ⌈R⌉₊

theorem le_exponent (R : ℚ) : (R:ℝ) ≤ (2:ℝ)^(exponent R) := by
  have h1 : (R:ℝ) ≤ ((⌈R⌉₊ : ℕ):ℝ) := by exact_mod_cast Nat.le_ceil R
  have h2 : ((⌈R⌉₊ : ℕ):ℝ) ≤ (((2^(exponent R) : ℕ)) : ℝ) := by
    exact_mod_cast Nat.le_pow_clog (by decide) _
  exact h1.trans (by simpa using h2)

noncomputable def sigma (raw : List Arc) (cap : ℕ) (R τ : ℚ) : ℚ :=
  SingleGuard.sigma raw cap (exponent R) τ

variable {raw : List Arc} (A : Template raw)

noncomputable def world (cap : ℕ) (R τ : ℚ) (x : Site raw cap → ℂ) : Site raw cap → Point :=
  StandaloneConstruction.world A cap (exponent R) τ x

noncomputable def output (cap : ℕ) (R τ : ℚ) (x : Site raw cap → ℂ) :
    Finset (Finset (Site raw cap)) :=
  StandaloneConstruction.output A cap (exponent R) τ x

theorem sigma_eq (cap : ℕ) (R τ : ℚ) :
    sigma raw cap R τ = SingleGuard.sigma raw cap (exponent R) τ := rfl

theorem sigma_pos (cap : ℕ) (R τ : ℚ) : 0 < sigma raw cap R τ :=
  SingleGuard.positive raw cap (exponent R) τ

theorem world_eq (cap : ℕ) (R τ : ℚ) (x : Site raw cap → ℂ) :
    world A cap R τ x = Mode.design (SingleGuard.cent A cap (exponent R) τ)
      (sigma raw cap R τ) x := rfl

theorem reading_of_le {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) {R : ℝ}
    (hR : R ≤ (2:ℝ)^s) (x : Site raw cap → ℂ)
    (hx : x ∉ nearTie A cap τ) (b : Block cap) (q : Cells A.D)
    (ok : ∀ i ∈ CellReading.support (chart A) b q, x i ∉ {z : ℂ | R < ‖z‖}) :
    (∀ z, cellSign (faceTable (StandaloneConstruction.output A cap s τ x)
        (fun j => (chart A b j).vertex) (fun _ => false) q) = some z → signs A cap b x q = z) ∧
    (cellSign (faceTable (StandaloneConstruction.output A cap s τ x)
        (fun j => (chart A b j).vertex) (fun _ => false) q) = none →
      ∃ i, x i ∈ {z : ℂ | R < ‖z‖} ∧
        LatticePacking.reaches (StandaloneConstruction.world A cap s τ x i)
          (cell A b q).pos) := by
  classical
  have small (i : Fin 4) : ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s :=
    (le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))).trans hR
  have gap : (τ:ℝ) < |GeometryFieldSigns.score A.contacts t u field (label A) b x q| :=
    lt_of_not_ge fun near => hx ⟨b,q,near⟩
  have tr := SingleGuard.tested A ht one x b q small gap
  obtain ⟨h,a,z,bound⟩ := SingleGuard.metric A ht one x b q small
  let S := Finset.univ.filter (fun i => x i ∉ {z : ℂ | R < ‖z‖})
  have keep := SingleGuard.keep A ht one (fun i : S => i.val) x
    (fun i => (le_of_not_gt (Finset.mem_filter.mp i.property).2).trans hR)
  have ob := GeometryObservation.observe (chart A b q) (valid_cell A b q)
    (StandaloneConstruction.world A cap s τ x) S
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)
    keep a z bound tr.1
  refine ⟨fun z hz => tr.2.trans (ob.1 z hz).symm,fun hnone => ?_⟩
  obtain ⟨i,hi,hnear⟩ := ob.2 hnone
  exact ⟨i,by simpa [S] using hi,hnear⟩

theorem local_disks_of_le {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) {R : ℝ}
    (hR : R ≤ (2:ℝ)^s) (x : Site raw cap → ℂ)
    (b : Block cap) (q : Cells A.D) (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ R) :
    let W := StandaloneConstruction.world A cap s τ x
    let S := Finset.univ.filter (fun i => ‖x i‖ ≤ R)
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
        ∃ i, R < ‖x i‖ ∧ LocalCircumdisk.sqdist (W i) o < (11/10:ℝ)^2)) := by
  intro W S o v
  have small (i : Fin 4) : ‖x ((chart A b q).vertex i)‖ ≤ (2:ℝ)^s := (nonlarge i).trans hR
  obtain ⟨h,a,z,bound⟩ := SingleGuard.metric A ht one x b q small
  have keep := SingleGuard.keep A ht one (fun i : S => i.val) x
    (fun i => (Finset.mem_filter.mp i.property).2.trans hR)
  have mem (i : Fin 4) : v i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonlarge i⟩
  obtain ⟨disks,faces⟩ := StandaloneDisks.local_disks (chart A b q) (valid_cell A b q) W S mem
    keep a z bound
  refine ⟨disks,fun hn => ⟨(faces hn).1,fun side miss => ?_⟩⟩
  obtain ⟨i,hi,close⟩ := (faces hn).2 side miss
  exact ⟨i,lt_of_not_ge fun le => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩),close⟩

theorem block_product_bound_of_le {cap s : ℕ} {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1) {R : ℝ}
    (hR : R ≤ (2:ℝ)^s)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (T : Finset (Finset (Site raw cap))) (I : Finset (Site raw cap)) :
    let ρ := Measure.pi (fun _ : Site raw cap => ν)
    let event := {x | StandaloneConstruction.output A cap s τ x = T ∧ x ∉ nearTie A cap τ ∧
      ∀ i, (i ∈ I ↔ R < ‖x i‖)}
    ρ.real event ≤ (16 * ν.real {z : ℂ | R < ‖z‖}) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => unread A T I b = 0),
            ρ.real (signs A cap b ⁻¹' {readSigns A T b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < unread A T I b),
            StandaloneLayout.peak ρ (signs A cap) b) ∧
      (event.Nonempty → (Finset.univ.filter (fun b => 0 < unread A T I b)).card ≤ 2 * I.card) := by
  obtain ⟨hf,ind⟩ := signs_law A cap ν μ law
  have mask := CellReading.mask (chart A) (injective A cap) (separation A cap)
  exact StandaloneLayout.block_product ν 0 {z : ℂ | R < ‖z‖}
    (measurableSet_lt measurable_const continuous_norm.measurable) (signs A cap) hf ind
    (CellReading.support (chart A))
    (Probability.locality A.D A.contacts t u (p raw cap) (c raw cap) (base A) (ready A) (chart A) _)
    mask.1 mask.2 (fun w => (cell A w.1 w.2).pos) (injective A cap) (separation A cap)
    (StandaloneConstruction.world A cap s τ) (StandaloneConstruction.output A cap s τ)
    (fun b j => (chart A b j).vertex) (fun _ _ => false)
    (nearTie A cap τ) (fun x hx b j ok z hz => (reading_of_le A ht one hR x hx b j ok).1 z hz)
    (fun x hx b j ok hz => (reading_of_le A ht one hR x hx b j ok).2 hz) T I

theorem rational_local_disks {cap : ℕ} {R τ : ℚ} (_hR : 1 ≤ R) (ht : 0 < τ) (one : τ < 1)
    (x : Site raw cap → ℂ) (b : Block cap) (q : Cells A.D)
    (nonlarge : ∀ i, ‖x ((chart A b q).vertex i)‖ ≤ R) :
    let W := world A cap R τ x
    let S := Finset.univ.filter (fun i => ‖x i‖ ≤ R)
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
        ∃ i, (R:ℝ) < ‖x i‖ ∧ LocalCircumdisk.sqdist (W i) o < (11/10:ℝ)^2)) := by
  exact local_disks_of_le A ht one.le (le_exponent R) x b q nonlarge

theorem rational_block_product_bound {cap : ℕ} {R τ : ℚ} (_hR : 1 ≤ R) (ht : 0 < τ) (one : τ < 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (T : Finset (Finset (Site raw cap))) (I : Finset (Site raw cap)) :
    let ρ := Measure.pi (fun _ : Site raw cap => ν)
    let event := {x | output A cap R τ x = T ∧ x ∉ nearTie A cap τ ∧ ∀ i, (i ∈ I ↔ (R:ℝ) < ‖x i‖)}
    ρ.real event ≤ (16 * ν.real {z : ℂ | (R:ℝ) < ‖z‖}) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => unread A T I b = 0),
            ρ.real (signs A cap b ⁻¹' {readSigns A T b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < unread A T I b),
            StandaloneLayout.peak ρ (signs A cap) b) ∧
      (event.Nonempty → (Finset.univ.filter (fun b => 0 < unread A T I b)).card ≤ 2 * I.card) := by
  exact block_product_bound_of_le A ht one.le (le_exponent R) ν μ law T I

theorem near_tie (cap : ℕ) {τ : ℚ} (hτ : 0 ≤ τ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) :
    (Measure.pi (fun _ : Site raw cap => ν)).real (nearTie A cap τ) ≤
      2 * Lg * (SingleSchedule.count A cap : ℝ) * τ :=
  StandaloneConstruction.near_tie A cap hτ ν μ law hLg dom

end MostLikelyDelaunay.DisksRational
