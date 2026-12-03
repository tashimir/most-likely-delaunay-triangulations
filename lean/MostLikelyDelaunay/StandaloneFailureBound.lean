-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.StandaloneConstruction

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MostLikelyDelaunay.StandaloneFailureBound

open GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder
open StandaloneConstruction

attribute [local irreducible] Enumerated.table SingleGuard.sigma GridSparseLabels.names
  SingleSchedule.bound SingleSchedule.tolerance SingleSchedule.index

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) :=
  Classical.decPred _

variable {raw : List Arc} (A : Template raw)

def exceptional (cap s : ℕ) (τ : ℚ) : Set (Site raw cap → ℂ) :=
  nearTie A cap τ ∪ {x | ¬ StabilityFaces.NoCollinear (world A cap s τ x)}

theorem exceptional_bound (cap s : ℕ) {τ : ℚ} (hτ : 0 ≤ τ) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) (ac : ν ≪ volume)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) :
    (Measure.pi (fun _ : Site raw cap => ν)).real (exceptional A cap s τ) ≤
      2 * Lg * (SingleSchedule.count A cap : ℝ) * τ := by
  have gen := StabilityGeneric.no_collinear ν ac
    (fun i => GridCurves.realPoint (SingleGuard.cent A cap s τ i))
    (s := ((SingleGuard.sigma raw cap s τ : ℚ) : ℝ))
    (by exact_mod_cast (SingleGuard.positive raw cap s τ).ne')
  rw [ae_iff] at gen
  have e : exceptional A cap s τ = nearTie A cap τ ∪ {w | ¬ StabilityFaces.NoCollinear
      (fun i => StabilityGeneric.point (GridCurves.realPoint (SingleGuard.cent A cap s τ i))
        ((SingleGuard.sigma raw cap s τ : ℚ) : ℝ) (w i))} := rfl
  rw [e,FaceTransfer.null_exception _ _ _ gen]
  exact near_tie A cap hτ ν μ law hLg dom

theorem geometric_eq (F : SingleSchedule.Constants) :
    SingleGuard.geometric A F =
      ⟨(Enumerated.sites raw (SingleSchedule.bound F raw)).length,
        fun i => GenericCentres.rescale
          (SingleGuard.sigma raw (SingleSchedule.bound F raw) (SingleSchedule.index F raw)
            (SingleSchedule.tolerance F A))
          (SingleGuard.cent A (SingleSchedule.bound F raw) (SingleSchedule.index F raw)
            (SingleSchedule.tolerance F A) i),
        SingleConcreteChart.answer A (List.finRange (table (SingleSchedule.bound F raw)).length)⟩ := rfl

theorem construction_failure_bound_fields (F : SingleSchedule.Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : SingleSchedule.Valid F ν μ)
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν ≪ volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length) :
    let cap := SingleSchedule.bound F raw
    let s := SingleSchedule.index F raw
    let τ : ℝ := SingleSchedule.tolerance F A
    let β : ℝ := SingleSchedule.beta F raw
    let Lg : ℝ := F.density
    let M : ℝ := SingleSchedule.count A cap
    let n : ℝ := (Enumerated.sites raw cap).length
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw cap => ν)) (signs A cap) b
    let pbar := fun T : Finset (Finset (Site raw cap)) =>
      (Measure.pi (fun _ : Site raw cap => ν)).real (Reduction.observed
        (fun i => GenericCentres.rescale (SingleGuard.sigma raw cap s (SingleSchedule.tolerance F A))
          (SingleGuard.cent A cap s (SingleSchedule.tolerance F A) i)) ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw
        (SingleConcreteChart.answer A (List.finRange (table cap).length) T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ 1 * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  classical
  intro cap s τ β Lg M n qR Pstar pbar
  let ρ := Measure.pi (fun _ : Site raw cap => ν)
  obtain ⟨ht,one,hb,clip,⟨b₀,good⟩,_,_⟩ :=
    SingleSchedule.budgets A F ν μ V law tail ac deg sim v
  have hβ : 0 ≤ β := by
    show (0:ℝ) ≤ (SingleSchedule.beta F raw : ℝ)
    exact_mod_cast hb.le
  have hβ' : β ≤ 1/2 := by
    show (SingleSchedule.beta F raw : ℝ) ≤ 1/2
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 clip
  obtain ⟨hf,ind⟩ := signs_law A cap ν μ law
  have mask := CellReading.mask (chart A) (injective A cap) (separation A cap)
  have hL : MeasurableSet (SingleSchedule.large s) :=
    measurableSet_lt measurable_const continuous_norm.measurable
  let N := exceptional A cap s (SingleSchedule.tolerance F A)
  have hN : ρ.real N ≤ 2 * Lg * M * τ :=
    exceptional_bound A cap s ht.le ν μ law ac (by positivity) V.dominates
  have hcard : (Fintype.card (Site raw cap) : ℝ) = n := congrArg Nat.cast (Fintype.card_fin _)
  have obs (T : Finset (Finset (Site raw cap))) :
      pbar T = ρ.real (output A cap s (SingleSchedule.tolerance F A) ⁻¹' {T}) := by
    change ρ.real (Reduction.observed (fun i => GenericCentres.rescale
      (SingleGuard.sigma raw cap s (SingleSchedule.tolerance F A))
      (SingleGuard.cent A cap s (SingleSchedule.tolerance F A) i)) ⁻¹' {T}) = _
    rw [observed_eq]
  have locality := Probability.locality A.D A.contacts t u (p raw cap) (c raw cap) (base A)
    (ready A) (chart A) (fun b => (field b:ℝ))
  refine ⟨fun T hT => ?_,?_⟩
  · have failed : ¬ Score.MaximumIndependent (GridForest.graph (encoded raw))
        (decodeFaces T (GridForest.graph (encoded raw)) (List.finRange (table cap).length)
          (fun _ => marked A.D A.contacts) (fun b q => (chart A b q).vertex) (fun _ _ => false)) := by
      intro hmax
      apply hT
      have e : SingleConcreteChart.answer A (List.finRange (table cap).length) T =
          Mode.answer raw (List.finRange (table cap).length) A.contacts
          (fun b q => (chart A b q).vertex) T :=
        SingleConcreteChart.answer_eq (cap := cap) A (List.finRange (table cap).length) T
      rw [e]
      exact Original.maximum_names sim hmax
    obtain ⟨smax,hsmax⟩ := StandaloneLayout.exists_peak ρ (signs A cap) b₀
    have cert := (good smax (fun z => (signs_mass A cap ν μ law b₀ z).symm.le.trans
      (((StandaloneLayout.le_peak ρ (signs A cap) b₀ z).trans_eq hsmax.symm).trans_eq
        (signs_mass A cap ν μ law b₀ smax)))).2
    have gap : ∀ b ∈ ({b₀} : Finset (Block cap)), ∀ z,
        ¬ LinearDecoding.correct (GridForest.graph (encoded raw)) (marked A.D A.contacts) z →
        ρ.real (signs A cap b ⁻¹' {z}) ≤ (1 - β) * StandaloneLayout.peak ρ (signs A cap) b := by
      intro b hb z hz
      rw [Finset.mem_singleton] at hb
      subst hb
      exact ((signs_mass A cap ν μ law _ z).le.trans (cert z hz).2).trans_eq
        (congrArg (fun y => (1 - β) * y) ((signs_mass A cap ν μ law _ smax).symm.trans hsmax))
    have up := StandaloneLayout.failure_upper ν 0 (SingleSchedule.large s) hL
      (GridForest.graph (encoded raw)) (List.finRange (table cap).length) (fun _ => marked A.D A.contacts)
      (signs A cap) hf ind hβ hβ' {b₀} (fun _ _ => List.mem_finRange _) gap
      (CellReading.support (chart A)) locality mask.1 mask.2 (fun w => (cell A w.1 w.2).pos)
      (injective A cap) (separation A cap) (world A cap s (SingleSchedule.tolerance F A))
      (output A cap s (SingleSchedule.tolerance F A)) (fun b j => (chart A b j).vertex) (fun _ _ => false) N
      (fun x hx b j ok z hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).1 z hz)
      (fun x hx b j ok hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).2 hz) T failed
    simp only [Finset.card_singleton] at up
    rw [obs T]
    calc ρ.real (output A cap s (SingleSchedule.tolerance F A) ⁻¹' {T})
        ≤ Real.exp (64 * (Fintype.card (Site raw cap) : ℝ) * qR) * (1 - β) ^ 1 * Pstar + ρ.real N := up
      _ ≤ Real.exp (64 * n * qR) * (1 - β) ^ 1 * Pstar + 2 * Lg * M * τ := by
        rw [hcard]; linarith only [hN]
  · have keep' : ∀ x ∉ N, let S := Finset.univ.filter (fun i => x i ∉ SingleSchedule.large s)
        StabilityFaces.Preserves (fun i : S => GridCurves.realPoint ((sites raw cap).get i.val))
          (fun i : S => Mode.design (SingleGuard.cent A cap s (SingleSchedule.tolerance F A))
            (SingleGuard.sigma raw cap s (SingleSchedule.tolerance F A)) x i.val) := by
      intro x _ S
      exact SingleGuard.keep A ht one (fun i : S => i.val) x
        (fun i => le_of_not_gt (Finset.mem_filter.mp i.property).2)
    have stable := SingleStableGlue.stable A cap (SingleGuard.cent A cap s (SingleSchedule.tolerance F A))
      (SingleGuard.sigma raw cap s (SingleSchedule.tolerance F A)) (SingleSchedule.large s) N keep'
      (fun x hx => by_contra fun bad => hx (Or.inr bad))
      (fun x hx b q ok => SingleGuard.tested A ht one x b q
        (fun i => le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
        (lt_of_not_ge fun near => hx (Or.inl ⟨b,q,near⟩)))
    obtain ⟨T,hT⟩ := StandaloneLayout.failure_lower ν 0 (SingleSchedule.large s) hL (signs A cap)
      hf ind (CellReading.support (chart A)) locality mask.1
      (output A cap s (SingleSchedule.tolerance F A)) N stable
    have hT' : (1 - 4 * (Fintype.card (Site raw cap) : ℝ) * qR) * Pstar - ρ.real N ≤
        ρ.real (output A cap s (SingleSchedule.tolerance F A) ⁻¹' {T}) := hT
    rw [hcard] at hT'
    refine ⟨T,?_⟩
    rw [obs T]
    linarith only [hT',hN]

theorem construction_failure_bound (F : SingleSchedule.Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : SingleSchedule.Valid F ν μ)
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν ≪ volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length) :
    let Q := SingleGuard.geometric A F
    let cap := SingleSchedule.bound F raw
    let s := SingleSchedule.index F raw
    let τ : ℝ := SingleSchedule.tolerance F A
    let β : ℝ := SingleSchedule.beta F raw
    let Lg : ℝ := F.density
    let M : ℝ := SingleSchedule.count A cap
    let n : ℝ := Q.n
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw cap => ν)) (signs A cap) b
    let pbar := fun T : Reduction.Faces Q.n =>
      (Measure.pi (fun _ : Fin Q.n => ν)).real (Reduction.observed Q.centres ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw (Q.decode T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ 1 * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  rw [geometric_eq A F]
  dsimp only
  exact construction_failure_bound_fields A F ν μ V law tail ac deg sim v

theorem general_failure_bound (cap s : ℕ) {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) (ac : ν ≪ volume)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) (sim : Simple raw)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (K : Finset (Block cap))
    (gap : ∀ a ∈ K, ∀ z,
      ¬ LinearDecoding.correct (GridForest.graph (encoded raw)) (marked A.D A.contacts) z →
      (Measure.pi (fun _ : Site raw cap => ν)).real (signs A cap a ⁻¹' {z}) ≤
        (1 - β) * StandaloneLayout.peak (Measure.pi (fun _ : Site raw cap => ν)) (signs A cap) a) :
    let M : ℝ := SingleSchedule.count A cap
    let n : ℝ := (Enumerated.sites raw cap).length
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw cap => ν)) (signs A cap) b
    let pbar := fun T : Finset (Finset (Site raw cap)) =>
      (Measure.pi (fun _ : Site raw cap => ν)).real (Reduction.observed
        (fun i => GenericCentres.rescale (SingleGuard.sigma raw cap s τ)
          (SingleGuard.cent A cap s τ i)) ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw
        (SingleConcreteChart.answer A (List.finRange (table cap).length) T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ K.card * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  classical
  intro M n qR Pstar pbar
  let ρ := Measure.pi (fun _ : Site raw cap => ν)
  obtain ⟨hf,ind⟩ := signs_law A cap ν μ law
  have mask := CellReading.mask (chart A) (injective A cap) (separation A cap)
  have hL : MeasurableSet (SingleSchedule.large s) :=
    measurableSet_lt measurable_const continuous_norm.measurable
  let N := exceptional A cap s τ
  have hN : ρ.real N ≤ 2 * Lg * M * τ :=
    exceptional_bound A cap s ht.le ν μ law ac hLg dom
  have hcard : (Fintype.card (Site raw cap) : ℝ) = n := congrArg Nat.cast (Fintype.card_fin _)
  have obs (T : Finset (Finset (Site raw cap))) :
      pbar T = ρ.real (output A cap s τ ⁻¹' {T}) := by
    change ρ.real (Reduction.observed (fun i => GenericCentres.rescale
      (SingleGuard.sigma raw cap s τ) (SingleGuard.cent A cap s τ i)) ⁻¹' {T}) = _
    rw [observed_eq]
  have locality := Probability.locality A.D A.contacts t u (p raw cap) (c raw cap) (base A)
    (ready A) (chart A) (fun b => (field b:ℝ))
  refine ⟨fun T hT => ?_,?_⟩
  · have failed : ¬ Score.MaximumIndependent (GridForest.graph (encoded raw))
        (decodeFaces T (GridForest.graph (encoded raw)) (List.finRange (table cap).length)
          (fun _ => marked A.D A.contacts) (fun b q => (chart A b q).vertex) (fun _ _ => false)) := by
      intro hmax
      apply hT
      have e : SingleConcreteChart.answer A (List.finRange (table cap).length) T =
          Mode.answer raw (List.finRange (table cap).length) A.contacts
          (fun b q => (chart A b q).vertex) T :=
        SingleConcreteChart.answer_eq (cap := cap) A (List.finRange (table cap).length) T
      rw [e]
      exact Original.maximum_names sim hmax
    have up := StandaloneLayout.failure_upper ν 0 (SingleSchedule.large s) hL
      (GridForest.graph (encoded raw)) (List.finRange (table cap).length) (fun _ => marked A.D A.contacts)
      (signs A cap) hf ind hβ hβ' K (fun _ _ => List.mem_finRange _) gap
      (CellReading.support (chart A)) locality mask.1 mask.2 (fun w => (cell A w.1 w.2).pos)
      (injective A cap) (separation A cap) (world A cap s τ)
      (output A cap s τ) (fun b j => (chart A b j).vertex) (fun _ _ => false) N
      (fun x hx b j ok z hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).1 z hz)
      (fun x hx b j ok hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).2 hz) T failed
    rw [obs T]
    calc ρ.real (output A cap s τ ⁻¹' {T})
        ≤ Real.exp (64 * (Fintype.card (Site raw cap) : ℝ) * qR) * (1 - β) ^ K.card * Pstar + ρ.real N := up
      _ ≤ Real.exp (64 * n * qR) * (1 - β) ^ K.card * Pstar + 2 * Lg * M * τ := by
        rw [hcard]; linarith only [hN]
  · have keep' : ∀ x ∉ N, let S := Finset.univ.filter (fun i => x i ∉ SingleSchedule.large s)
        StabilityFaces.Preserves (fun i : S => GridCurves.realPoint ((sites raw cap).get i.val))
          (fun i : S => Mode.design (SingleGuard.cent A cap s τ)
            (SingleGuard.sigma raw cap s τ) x i.val) := by
      intro x _ S
      exact SingleGuard.keep A ht one (fun i : S => i.val) x
        (fun i => le_of_not_gt (Finset.mem_filter.mp i.property).2)
    have stable := SingleStableGlue.stable A cap (SingleGuard.cent A cap s τ)
      (SingleGuard.sigma raw cap s τ) (SingleSchedule.large s) N keep'
      (fun x hx => by_contra fun bad => hx (Or.inr bad))
      (fun x hx b q ok => SingleGuard.tested A ht one x b q
        (fun i => le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
        (lt_of_not_ge fun near => hx (Or.inl ⟨b,q,near⟩)))
    obtain ⟨T,hT⟩ := StandaloneLayout.failure_lower ν 0 (SingleSchedule.large s) hL (signs A cap)
      hf ind (CellReading.support (chart A)) locality mask.1
      (output A cap s τ) N stable
    have hT' : (1 - 4 * (Fintype.card (Site raw cap) : ℝ) * qR) * Pstar - ρ.real N ≤
        ρ.real (output A cap s τ ⁻¹' {T}) := hT
    rw [hcard] at hT'
    refine ⟨T,?_⟩
    rw [obs T]
    linarith only [hT',hN]

end MostLikelyDelaunay.StandaloneFailureBound
