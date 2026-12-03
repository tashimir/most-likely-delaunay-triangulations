-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ExactBlockProduct
import MostLikelyDelaunay.FaceTransfer

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.StandaloneLayout

open LatticePacking ReadDecoder

section Peak

variable {Ω B : Type*} [MeasurableSpace Ω] {Q : B → Type*} [∀ b, Fintype (Q b)]

noncomputable def peak (ρ : Measure Ω) (f : ∀ b, Ω → Q b → Bool) (b : B) : ℝ :=
  ⨆ s : Q b → Bool, ρ.real (f b ⁻¹' {s})

theorem le_peak (ρ : Measure Ω) (f : ∀ b, Ω → Q b → Bool) (b : B) (s : Q b → Bool) :
    ρ.real (f b ⁻¹' {s}) ≤ peak ρ f b :=
  le_ciSup (f := fun s : Q b → Bool => ρ.real (f b ⁻¹' {s})) (Set.finite_range _).bddAbove s

theorem exists_peak (ρ : Measure Ω) (f : ∀ b, Ω → Q b → Bool) (b : B) :
    ∃ s, ρ.real (f b ⁻¹' {s}) = peak ρ f b :=
  exists_eq_ciSup_of_finite

end Peak

variable {ι X B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] [MeasurableSpace X]

section Product

variable {Q : B → Type*} [∀ b, Fintype (Q b)]

theorem block_product (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X)
    (hL : MeasurableSet L)
    (f : ∀ b, (ι → X) → Q b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (support : ∀ b, Q b → Finset ι)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (small : ∀ i, (ObservationMask.sources support i).card ≤ 2)
    (oneBlock : ∀ i, ∀ c ∈ ObservationMask.sources support i,
      ∀ e ∈ ObservationMask.sources support i, c.1 = e.1)
    (loc : Sigma Q → Grid) (injective : Function.Injective loc)
    (apart : ∀ c e : Sigma Q, c.1 ≠ e.1 → 16 ≤ sqdist (centre (loc c)) (centre (loc e)))
    (position : (ι → X) → ι → Point)
    (faces : (ι → X) → Finset (Finset ι)) (vertices : ∀ b, Q b → Fin 4 → ι)
    (signAC : ∀ b, Q b → Bool) (N : Set (ι → X))
    (correct_read : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) → ∀ z,
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = some z → f b x j = z)
    (lost : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) →
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = none →
      ∃ i, x i ∈ L ∧ reaches (position x i) (loc ⟨b,j⟩))
    (T : Finset (Finset ι)) (I : Finset ι) :
    let ρ := Measure.pi (fun _ : ι => μ)
    let seen := fun b j => cellSign (faceTable T (vertices b) (signAC b) j)
    let k := fun b => (ObservationMask.missing I support seen b).card
    let sT := ObservationMask.value seen
    ρ.real {x | faces x = T ∧ x ∉ N ∧ ∀ i, (i ∈ I ↔ x i ∈ L)} ≤
      (16 * μ.real L) ^ I.card *
        ((∏ b ∈ Finset.univ.filter (fun b => k b = 0), ρ.real (f b ⁻¹' {sT b})) *
          ∏ b ∈ Finset.univ.filter (fun b => 0 < k b), peak ρ f b) ∧
    ({x | faces x = T ∧ x ∉ N ∧ ∀ i, (i ∈ I ↔ x i ∈ L)}.Nonempty →
      (Finset.univ.filter (fun b => 0 < k b)).card ≤ 2 * I.card) := by
  classical
  intro ρ seen k sT
  choose mode hmode using exists_peak ρ f
  have best (b : B) (t : Q b → Bool) : ρ.real (f b ⁻¹' {t}) ≤ ρ.real (f b ⁻¹' {mode b}) :=
    (le_peak ρ f b t).trans_eq (hmode b).symm
  have h := ExactBlockProduct.observed_blocks μ x₀ f hf ind mode best support seen depends loc
    injective apart position (faces ⁻¹' {T}) N L hL I (fun i _ => small i) (fun i _ => oneBlock i)
    (by
      intro x hx b j hj z hz
      have e : faces x = T := hx.1
      exact correct_read x hx.2.1 b j (fun i hi hl => hj i ((hx.2.2 i).2 hl) hi) z (by rw [e]; exact hz))
    (by
      intro x hx b j hnone hj
      have e : faces x = T := hx.1
      obtain ⟨i,hiL,near⟩ := lost x hx.2.1 b j (fun i hi hl => hj i ((hx.2.2 i).2 hl) hi)
        (by rw [e]; exact hnone)
      exact ⟨i,(hx.2.2 i).2 hiL,near⟩)
  dsimp only at h
  simp only [ExactBlockProduct.product] at h
  have e : (∏ b ∈ Finset.univ.filter (fun b => 0 < k b), ρ.real (f b ⁻¹' {mode b})) =
      ∏ b ∈ Finset.univ.filter (fun b => 0 < k b), peak ρ f b :=
    Finset.prod_congr rfl fun b _ => hmode b
  rw [← e]
  exact h

end Product

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : B → V → Type*} {E : B → Type*} [∀ b v, Fintype (C b v)] [∀ b, Fintype (E b)]

open FaceTransfer

theorem failure_upper (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X)
    (hL : MeasurableSet L) (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B)
    (d : ∀ b v, C b v)
    (f : ∀ b, (ι → X) → Cell C E b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1/2) (K : Finset B) (listed : ∀ b ∈ K, b ∈ order)
    (gap : ∀ b ∈ K, ∀ s, ¬ LinearDecoding.correct G (d b) s →
      (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s}) ≤
        (1-β) * peak (Measure.pi (fun _ : ι => μ)) f b)
    (support : ∀ b, Cell C E b → Finset ι)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (small : ∀ i, (ObservationMask.sources support i).card ≤ 2)
    (oneBlock : ∀ i, ∀ c ∈ ObservationMask.sources support i,
      ∀ e ∈ ObservationMask.sources support i, c.1 = e.1)
    (loc : Sigma (Cell C E) → Grid) (injective : Function.Injective loc)
    (apart : ∀ c e : Sigma (Cell C E), c.1 ≠ e.1 → 16 ≤ sqdist (centre (loc c)) (centre (loc e)))
    (position : (ι → X) → ι → Point)
    (faces : (ι → X) → Finset (Finset ι)) (vertices : ∀ b, Cell C E b → Fin 4 → ι)
    (signAC : ∀ b, Cell C E b → Bool) (N : Set (ι → X))
    (correct_read : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) → ∀ z,
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = some z → f b x j = z)
    (lost : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) →
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = none →
      ∃ i, x i ∈ L ∧ reaches (position x i) (loc ⟨b,j⟩))
    (T : Finset (Finset ι))
    (failed : ¬ Score.MaximumIndependent G (decodeFaces T G order d vertices signAC)) :
    let ρ := Measure.pi (fun _ : ι => μ)
    ρ.real (faces ⁻¹' {T}) ≤
      Real.exp (64 * Fintype.card ι * μ.real L) * (1-β) ^ K.card * (∏ b, peak ρ f b) + ρ.real N := by
  classical
  intro ρ
  refine FailureTransfer.upper μ x₀ f hf ind (peak ρ f) (le_peak ρ f) hb hb' K.card
    (faces ⁻¹' {T}) N L hL ?_
  intro I hx
  let table (b : B) := faceTable T (vertices b) (signAC b)
  let obs (b : B) (j : Cell C E b) := cellSign (table b j)
  let U := ObservationMask.missing I support obs
  let s := ObservationMask.value obs
  obtain ⟨x,hx⟩ := hx
  have witnessId : faces x = T := hx.1
  have counts := ObservationMask.counts I support obs loc injective apart
    (fun i _ => small i) (fun i _ => oneBlock i) (position x) (by
      intro b j missing untouched
      have away : ∀ i ∈ support b j, x i ∉ L :=
        fun i hi hlarge => untouched i ((hx.2.2 i).2 hlarge) hi
      obtain ⟨i,hi,near⟩ := lost x hx.2.1 b j away (by simpa [witnessId,obs,table] using missing)
      exact ⟨i,(hx.2.2 i).2 hi,near⟩)
  exact DecodedReading.of_faces μ G f (peak ρ f) β order d table (faces ⁻¹' {T}) N L I U s
    K listed counts.1 counts.2 (by
      intro y hy b j hout
      obtain ⟨observed,clean⟩ := ObservationMask.outside I support obs b j hout
      have idy : faces y = T := hy.1
      exact correct_read y hy.2.1 b j (fun i hi hl => clean i ((hy.2.2 i).2 hl) hi) _
        (by simpa [idy,table,obs] using observed)) (by
      intro b j hj
      exact (ObservationMask.outside I support obs b j hj).1) (by
      intro b j hj x' y eq
      have clean := (ObservationMask.outside I support obs b j hj).2
      exact depends b j _ _ (fun i hi => eq i (fun hi' => clean i hi' hi))) gap failed

omit [DecidableEq B] in

theorem failure_lower {Q : B → Type*} [∀ b, Fintype (Q b)] {Y : Type*} [Inhabited Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X) (hL : MeasurableSet L)
    (f : ∀ b, (ι → X) → Q b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (support : ∀ b, Q b → Finset ι)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (small : ∀ i, (ObservationMask.sources support i).card ≤ 2)
    (faces : (ι → X) → Y) (N : Set (ι → X))
    (stable : ∀ x y, x ∉ N → y ∉ N → (∀ i, x i ∉ L) → (∀ i, y i ∉ L) →
      (∀ b, f b x = f b y) → faces x = faces y) :
    let ρ := Measure.pi (fun _ : ι => μ)
    ∃ T, (1 - 4 * Fintype.card ι * μ.real L) * (∏ b, peak ρ f b) - ρ.real N ≤
      ρ.real (faces ⁻¹' {T}) := by
  classical
  intro ρ
  choose s₀ hs₀ using exists_peak ρ f
  have uniq : ∃ wit, ∀ x, (x ∉ N ∧ ∀ i, x i ∉ L) → (fun b => f b x) = s₀ → faces x = wit := by
    by_cases h : ∃ x, (x ∉ N ∧ ∀ i, x i ∉ L) ∧ (fun b => f b x) = s₀
    · obtain ⟨y,hy,sy⟩ := h
      exact ⟨faces y,fun x hx eq => stable x y hx.1 hy.1 hx.2 hy.2 (congrFun (eq.trans sy.symm))⟩
    · exact ⟨default,fun x hx eq => (h ⟨x,hx,eq⟩).elim⟩
  obtain ⟨wit,hw⟩ := uniq
  let s (j : Sigma Q) := s₀ j.1 j.2
  have modeP : ρ.real ((FullPattern.flatten f) ⁻¹' {s}) = ∏ b, peak ρ f b := by
    rw [FullPattern.mass ρ f ind s]
    exact Finset.prod_congr rfl fun b _ => hs₀ b
  have allP (z : Sigma Q → Bool) : ρ.real ((FullPattern.flatten f) ⁻¹' {z}) ≤ ∏ b, peak ρ f b := by
    rw [FullPattern.mass ρ f ind z]
    exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun b _ => le_peak ρ f b _
  refine ⟨wit,SurvivingMode.lower μ x₀ L hL _ (FullPattern.measurable_flatten f hf) s
    (ObservationMask.sources support) small ?_ (faces ⁻¹' {wit}) N ?_ modeP allP⟩
  · intro i x y same j outside
    apply depends j.1 j.2 x y
    intro k hk
    apply same k
    rintro rfl
    exact outside ((ObservationMask.mem_sources ..).2 hk)
  · intro x he hn hl
    exact hw x ⟨hn,hl⟩ (funext fun b => funext fun i => congrFun he ⟨b,i⟩)

end MostLikelyDelaunay.StandaloneLayout
