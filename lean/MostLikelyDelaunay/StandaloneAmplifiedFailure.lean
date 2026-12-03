-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.StandaloneAmplified

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace MostLikelyDelaunay.StandaloneAmplifiedFailure

open GridEdgeListProducer GridSparseLabels SingleConstruction GeomTable GeomTemplate
open GeometryLabels Probability IncirclePolynomial LocalFaces ReadDecoder
open StandaloneAmplified

attribute [local irreducible] GeomTable.table RepeatedGuard.sigma GridSparseLabels.names
  SingleSchedule.bound ProbSchedule.tolerance ProbSchedule.index

noncomputable local instance (L : Set ℂ) (x : I→ℂ) : DecidablePred (fun i => x i∉L) :=
  Classical.decPred _

variable {raw : List Arc} (A : Template raw)

theorem geometric_eq (F : SingleSchedule.Constants) (code : ℕ) (c : ℚ) :
    ProbSemantic.geometric F A code c =
      ⟨(GeomTable.sites raw code).length,
        fun i => GenericCentres.rescale
          (RepeatedGuard.sigma raw code (ProbSchedule.index F raw code)
            (ProbSchedule.tolerance F A code c))
          (RepeatedGuard.cent A code (ProbSchedule.index F raw code)
            (ProbSchedule.tolerance F A code c) i),
        RepeatedConcreteChart.answer A (List.finRange (GeomTable.table code).length)⟩ := rfl

theorem repeated_failure_bound_fields (F : SingleSchedule.Constants) (r : ℕ) (c : ℚ)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : SingleSchedule.Valid F ν μ)
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν ≪ volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length)
    (hr : 1 ≤ r) (hc : 0 < c) (hc1 : c ≤ 1) :
    let code := key (SingleSchedule.bound F raw) r
    let s := ProbSchedule.index F raw code
    let τ : ℝ := ProbSchedule.tolerance F A code c
    let β : ℝ := SingleSchedule.beta F raw
    let Lg : ℝ := F.density
    let M : ℝ := GeomSize.count A code
    let n : ℝ := (GeomTable.sites raw code).length
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw code => ν)) (signs A code) b
    let pbar := fun T : Finset (Finset (Site raw code)) =>
      (Measure.pi (fun _ : Site raw code => ν)).real (Reduction.observed
        (fun i => GenericCentres.rescale (RepeatedGuard.sigma raw code s (ProbSchedule.tolerance F A code c))
          (RepeatedGuard.cent A code s (ProbSchedule.tolerance F A code c) i)) ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw
        (RepeatedConcreteChart.answer A (List.finRange (GeomTable.table code).length) T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ r * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  classical
  intro code s τ β Lg M n qR Pstar pbar
  let ρ := Measure.pi (fun _ : Site raw code => ν)
  let τq := ProbSchedule.tolerance F A code c
  obtain ⟨hb,clip,b,good⟩ := V.block raw A deg sim v
  let b₀ := copyIdx (SingleSchedule.bound F raw) r ⟨0,hr⟩ b
  obtain ⟨ht,one,_,_⟩ := ProbSchedule.budgets A F code c ν μ V law tail ac v b₀ hb clip hc hc1
  obtain ⟨K,card,cert⟩ := ProbSchedule.suitable (r := r) A μ b good
  have hβ : 0 ≤ β := by
    show (0:ℝ) ≤ (SingleSchedule.beta F raw : ℝ)
    exact_mod_cast hb.le
  have hβ' : β ≤ 1/2 := by
    show (SingleSchedule.beta F raw : ℝ) ≤ 1/2
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 clip
  obtain ⟨hf,ind⟩ := signs_law A code ν μ law
  have mask := CellReading.mask (chart A) (injective A code) (separation A code)
  have hL : MeasurableSet (SingleSchedule.large s) :=
    measurableSet_lt measurable_const continuous_norm.measurable
  let N := exceptional A code s τq
  have hN : ρ.real N ≤ 2 * Lg * M * τ :=
    exceptional_bound A code s ht.le ν μ law ac (by positivity) V.dominates
  have hcard : (Fintype.card (Site raw code) : ℝ) = n := congrArg Nat.cast (Fintype.card_fin _)
  have obs (T : Finset (Finset (Site raw code))) : pbar T = ρ.real (output A code s τq ⁻¹' {T}) := by
    change ρ.real (Reduction.observed (fun i => GenericCentres.rescale
      (RepeatedGuard.sigma raw code s τq) (RepeatedGuard.cent A code s τq i)) ⁻¹' {T}) = _
    rw [observed_eq]
  have locality := Probability.locality A.D A.contacts t u (p raw code) (GeomTable.c raw code)
    (base A) (ready A) (chart A) (fun b => (field b:ℝ))
  refine ⟨fun T hT => ?_,?_⟩
  · have failed : ¬ Score.MaximumIndependent (GridForest.graph (encoded raw))
        (decodeFaces T (GridForest.graph (encoded raw)) (List.finRange (GeomTable.table code).length)
          (fun _ => marked A.D A.contacts) (fun b q => (chart A b q).vertex) (fun _ _ => false)) := by
      intro hmax
      apply hT
      have e : RepeatedConcreteChart.answer A (List.finRange (GeomTable.table code).length) T =
          Mode.answer raw (List.finRange (GeomTable.table code).length) A.contacts
          (fun b q => (chart A b q).vertex) T :=
        RepeatedConcreteChart.answer_eq (cap := code) A (List.finRange (GeomTable.table code).length) T
      rw [e]
      exact Original.maximum_names sim hmax
    have gap : ∀ a ∈ K, ∀ z,
        ¬ LinearDecoding.correct (GridForest.graph (encoded raw)) (marked A.D A.contacts) z →
        ρ.real (signs A code a ⁻¹' {z}) ≤ (1 - β) * StandaloneLayout.peak ρ (signs A code) a := by
      intro a ha z hz
      obtain ⟨smax,hsmax⟩ := StandaloneLayout.exists_peak ρ (signs A code) a
      have loss := (cert a ha smax (fun w => (signs_mass A code ν μ law a w).symm.le.trans
        (((StandaloneLayout.le_peak ρ (signs A code) a w).trans_eq hsmax.symm).trans_eq
          (signs_mass A code ν μ law a smax)))).2
      exact ((signs_mass A code ν μ law a z).le.trans (loss z hz).2).trans_eq
        (congrArg (fun y => (1 - β) * y) ((signs_mass A code ν μ law a smax).symm.trans hsmax))
    have up := StandaloneLayout.failure_upper ν 0 (SingleSchedule.large s) hL
      (GridForest.graph (encoded raw)) (List.finRange (GeomTable.table code).length)
      (fun _ => marked A.D A.contacts) (signs A code) hf ind hβ hβ' K (fun _ _ => List.mem_finRange _) gap
      (CellReading.support (chart A)) locality mask.1 mask.2 (fun w => (cell A w.1 w.2).pos)
      (injective A code) (separation A code) (world A code s τq) (output A code s τq)
      (fun b j => (chart A b j).vertex) (fun _ _ => false) N
      (fun x hx b j ok z hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).1 z hz)
      (fun x hx b j ok hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).2 hz) T failed
    rw [card] at up
    rw [obs T]
    calc ρ.real (output A code s τq ⁻¹' {T})
        ≤ Real.exp (64 * (Fintype.card (Site raw code) : ℝ) * qR) * (1 - β) ^ r * Pstar + ρ.real N := up
      _ ≤ Real.exp (64 * n * qR) * (1 - β) ^ r * Pstar + 2 * Lg * M * τ := by
        rw [hcard]; linarith only [hN]
  · have keep' : ∀ x ∉ N, let S := Finset.univ.filter (fun i => x i ∉ SingleSchedule.large s)
        StabilityFaces.Preserves
          (fun i : S => GridCurves.realPoint ((GeomTable.sites raw code).get i.val))
          (fun i : S => Mode.design (RepeatedGuard.cent A code s τq)
            (RepeatedGuard.sigma raw code s τq) x i.val) := by
      intro x _ S
      exact RepeatedGuard.keep A ht one (fun i : S => i.val) x
        (fun i => le_of_not_gt (Finset.mem_filter.mp i.property).2)
    have stable := RepeatedStableGlue.stable A code (RepeatedGuard.cent A code s τq)
      (RepeatedGuard.sigma raw code s τq) (SingleSchedule.large s) N keep'
      (fun x hx => by_contra fun bad => hx (Or.inr bad))
      (fun x hx b q ok => RepeatedGuard.tested A ht one x b q
        (fun i => le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
        (lt_of_not_ge fun near => hx (Or.inl ⟨b,q,near⟩)))
    obtain ⟨T,hT⟩ := StandaloneLayout.failure_lower ν 0 (SingleSchedule.large s) hL (signs A code)
      hf ind (CellReading.support (chart A)) locality mask.1 (output A code s τq) N stable
    have hT' : (1 - 4 * (Fintype.card (Site raw code) : ℝ) * qR) * Pstar - ρ.real N ≤
        ρ.real (output A code s τq ⁻¹' {T}) := hT
    rw [hcard] at hT'
    refine ⟨T,?_⟩
    rw [obs T]
    linarith only [hT',hN]

theorem repeated_failure_bound (F : SingleSchedule.Constants) (r : ℕ) (c : ℚ)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : SingleSchedule.Valid F ν μ)
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν ≪ volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length)
    (hr : 1 ≤ r) (hc : 0 < c) (hc1 : c ≤ 1) :
    let code := key (SingleSchedule.bound F raw) r
    let Q := ProbSemantic.geometric F A code c
    let s := ProbSchedule.index F raw code
    let τ : ℝ := ProbSchedule.tolerance F A code c
    let β : ℝ := SingleSchedule.beta F raw
    let Lg : ℝ := F.density
    let M : ℝ := GeomSize.count A code
    let n : ℝ := Q.n
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw code => ν)) (signs A code) b
    let pbar := fun T : Reduction.Faces Q.n =>
      (Measure.pi (fun _ : Fin Q.n => ν)).real (Reduction.observed Q.centres ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw (Q.decode T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ r * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  dsimp only
  rw [geometric_eq A F (key (SingleSchedule.bound F raw) r) c]
  dsimp only
  exact repeated_failure_bound_fields A F r c ν μ V law tail ac deg sim v hr hc hc1

theorem general_failure_bound (code s : ℕ) {τ : ℚ} (ht : 0 < τ) (one : τ ≤ 1)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ w : ℂ, ‖w‖=1 → MeasurePreserving (fun z => inner ℝ w z) ν μ) (ac : ν ≪ volume)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (dom : μ ≤ ENNReal.ofReal Lg • volume) (sim : Simple raw)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (K : Finset (Block code))
    (gap : ∀ a ∈ K, ∀ z,
      ¬ LinearDecoding.correct (GridForest.graph (encoded raw)) (marked A.D A.contacts) z →
      (Measure.pi (fun _ : Site raw code => ν)).real (signs A code a ⁻¹' {z}) ≤
        (1 - β) * StandaloneLayout.peak (Measure.pi (fun _ : Site raw code => ν)) (signs A code) a) :
    let M : ℝ := GeomSize.count A code
    let n : ℝ := (GeomTable.sites raw code).length
    let qR := ν.real {z : ℂ | (2:ℝ)^s < ‖z‖}
    let Pstar := ∏ b, StandaloneLayout.peak (Measure.pi (fun _ : Site raw code => ν)) (signs A code) b
    let pbar := fun T : Finset (Finset (Site raw code)) =>
      (Measure.pi (fun _ : Site raw code => ν)).real (Reduction.observed
        (fun i => GenericCentres.rescale (RepeatedGuard.sigma raw code s τ)
          (RepeatedGuard.cent A code s τ i)) ⁻¹' {T})
    (∀ T, ¬ Original.maximum raw
        (RepeatedConcreteChart.answer A (List.finRange (GeomTable.table code).length) T) →
      pbar T ≤ Real.exp (64 * n * qR) * (1 - β) ^ K.card * Pstar + 2 * Lg * M * τ) ∧
    (∃ T, (1 - 4 * n * qR) * Pstar - 2 * Lg * M * τ ≤ pbar T) := by
  classical
  intro M n qR Pstar pbar
  let ρ := Measure.pi (fun _ : Site raw code => ν)
  obtain ⟨hf,ind⟩ := signs_law A code ν μ law
  have mask := CellReading.mask (chart A) (injective A code) (separation A code)
  have hL : MeasurableSet (SingleSchedule.large s) :=
    measurableSet_lt measurable_const continuous_norm.measurable
  let N := exceptional A code s τ
  have hN : ρ.real N ≤ 2 * Lg * M * τ :=
    exceptional_bound A code s ht.le ν μ law ac hLg dom
  have hcard : (Fintype.card (Site raw code) : ℝ) = n := congrArg Nat.cast (Fintype.card_fin _)
  have obs (T : Finset (Finset (Site raw code))) : pbar T = ρ.real (output A code s τ ⁻¹' {T}) := by
    change ρ.real (Reduction.observed (fun i => GenericCentres.rescale
      (RepeatedGuard.sigma raw code s τ) (RepeatedGuard.cent A code s τ i)) ⁻¹' {T}) = _
    rw [observed_eq]
  have locality := Probability.locality A.D A.contacts t u (p raw code) (GeomTable.c raw code)
    (base A) (ready A) (chart A) (fun b => (field b:ℝ))
  refine ⟨fun T hT => ?_,?_⟩
  · have failed : ¬ Score.MaximumIndependent (GridForest.graph (encoded raw))
        (decodeFaces T (GridForest.graph (encoded raw)) (List.finRange (GeomTable.table code).length)
          (fun _ => marked A.D A.contacts) (fun b q => (chart A b q).vertex) (fun _ _ => false)) := by
      intro hmax
      apply hT
      have e : RepeatedConcreteChart.answer A (List.finRange (GeomTable.table code).length) T =
          Mode.answer raw (List.finRange (GeomTable.table code).length) A.contacts
          (fun b q => (chart A b q).vertex) T :=
        RepeatedConcreteChart.answer_eq (cap := code) A (List.finRange (GeomTable.table code).length) T
      rw [e]
      exact Original.maximum_names sim hmax
    have up := StandaloneLayout.failure_upper ν 0 (SingleSchedule.large s) hL
      (GridForest.graph (encoded raw)) (List.finRange (GeomTable.table code).length)
      (fun _ => marked A.D A.contacts) (signs A code) hf ind hβ hβ' K (fun _ _ => List.mem_finRange _) gap
      (CellReading.support (chart A)) locality mask.1 mask.2 (fun w => (cell A w.1 w.2).pos)
      (injective A code) (separation A code) (world A code s τ) (output A code s τ)
      (fun b j => (chart A b j).vertex) (fun _ _ => false) N
      (fun x hx b j ok z hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).1 z hz)
      (fun x hx b j ok hz => (reading A ht one x (fun h => hx (Or.inl h)) b j ok).2 hz) T failed
    rw [obs T]
    calc ρ.real (output A code s τ ⁻¹' {T})
        ≤ Real.exp (64 * (Fintype.card (Site raw code) : ℝ) * qR) * (1 - β) ^ K.card * Pstar + ρ.real N := up
      _ ≤ Real.exp (64 * n * qR) * (1 - β) ^ K.card * Pstar + 2 * Lg * M * τ := by
        rw [hcard]; linarith only [hN]
  · have keep' : ∀ x ∉ N, let S := Finset.univ.filter (fun i => x i ∉ SingleSchedule.large s)
        StabilityFaces.Preserves
          (fun i : S => GridCurves.realPoint ((GeomTable.sites raw code).get i.val))
          (fun i : S => Mode.design (RepeatedGuard.cent A code s τ)
            (RepeatedGuard.sigma raw code s τ) x i.val) := by
      intro x _ S
      exact RepeatedGuard.keep A ht one (fun i : S => i.val) x
        (fun i => le_of_not_gt (Finset.mem_filter.mp i.property).2)
    have stable := RepeatedStableGlue.stable A code (RepeatedGuard.cent A code s τ)
      (RepeatedGuard.sigma raw code s τ) (SingleSchedule.large s) N keep'
      (fun x hx => by_contra fun bad => hx (Or.inr bad))
      (fun x hx b q ok => RepeatedGuard.tested A ht one x b q
        (fun i => le_of_not_gt (ok _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
        (lt_of_not_ge fun near => hx (Or.inl ⟨b,q,near⟩)))
    obtain ⟨T,hT⟩ := StandaloneLayout.failure_lower ν 0 (SingleSchedule.large s) hL (signs A code)
      hf ind (CellReading.support (chart A)) locality mask.1 (output A code s τ) N stable
    have hT' : (1 - 4 * (Fintype.card (Site raw code) : ℝ) * qR) * Pstar - ρ.real N ≤
        ρ.real (output A code s τ ⁻¹' {T}) := hT
    rw [hcard] at hT'
    refine ⟨T,?_⟩
    rw [obs T]
    linarith only [hT',hN]

end MostLikelyDelaunay.StandaloneAmplifiedFailure
