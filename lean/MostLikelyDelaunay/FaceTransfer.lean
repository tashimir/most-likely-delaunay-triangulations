-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ObservationMask
import MostLikelyDelaunay.DecodedReading
import MostLikelyDelaunay.ModalTransfer

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MostLikelyDelaunay.FaceTransfer

open LatticePacking ReadDecoder

theorem null_exception {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (near exceptional : Set Ω) (h : μ exceptional = 0) :
    μ.real (near ∪ exceptional) = μ.real near := by
  apply congrArg ENNReal.toReal
  apply le_antisymm
  · exact (measure_union_le ..).trans_eq (by simp [h])
  · exact measure_mono Set.subset_union_left

variable {ι X B V : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
variable [MeasurableSpace X] [Fintype V] [DecidableEq V]
variable {C : B → V → Type*} {E : B → Type*} [∀ b v,Fintype (C b v)] [∀ b,Fintype (E b)]

abbrev Cell (C : B → V → Type*) (E : B → Type*) (b : B) := Sigma (C b) ⊕ E b

theorem maximum_of_modal_faces
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) (L : Set X) (hL : MeasurableSet L)
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : List B) (d : ∀ b v, C b v)
    (f : ∀ b, (ι → X) → Cell C E b → Bool) (hf : ∀ b, Measurable (f b))
    (ind : iIndepFun f (Measure.pi (fun _ : ι => μ)))
    (s₀ : ∀ b, Cell C E b → Bool) (best : ∀ b s, (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s}) ≤
      (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s₀ b}))
    (β : ℝ) (hb : 0 < β) (hb' : β ≤ 1/2)
    (b₀ : B) (listed : b₀ ∈ order)
    (gap : ∀ s, ¬ LinearDecoding.correct G (d b₀) s →
      (Measure.pi (fun _ : ι => μ)).real (f b₀ ⁻¹' {s}) ≤
      (1-β)*(Measure.pi (fun _ : ι => μ)).real (f b₀ ⁻¹' {s₀ b₀}))
    (support : ∀ b, Cell C E b → Finset ι)
    (depends : ∀ b j (x y : ι → X), (∀ i ∈ support b j, x i = y i) → f b x j = f b y j)
    (small : ∀ i, (ObservationMask.sources support i).card ≤ 2)
    (oneBlock : ∀ i, ∀ c ∈ ObservationMask.sources support i, ∀ e ∈ ObservationMask.sources support i, c.1 = e.1)
    (loc : Sigma (Cell C E) → Grid) (injective : Function.Injective loc)
    (apart : ∀ c e, c.1 ≠ e.1 → 16 ≤ sqdist (centre (loc c)) (centre (loc e)))
    (position : (ι → X) → ι → Point)
    (faces : (ι → X) → Finset (Finset ι)) (vertices : ∀ b, Cell C E b → Fin 4 → ι)
    (signAC : ∀ b, Cell C E b → Bool)
    (N : Set (ι → X)) (confine : 256*Fintype.card ι*μ.real L ≤ β)
    (rare : (Measure.pi (fun _ : ι => μ)).real N ≤ β/(8*2^Fintype.card (Sigma (Cell C E))))
    (correct_read : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) → ∀ z,
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = some z → f b x j = z)
    (lost : ∀ x ∉ N, ∀ b j, (∀ i ∈ support b j, x i ∉ L) →
      cellSign (faceTable (faces x) (vertices b) (signAC b) j) = none →
      ∃ i, x i ∈ L ∧ reaches (position x i) (loc ⟨b,j⟩))
    (witness : Finset (Finset ι))
    (stable : ∀ x, (∀ b, f b x = s₀ b) → x ∉ N → (∀ i, x i ∉ L) → faces x = witness) :
    ∀ mode, (∀ t, (Measure.pi (fun _ : ι => μ)).real (faces ⁻¹' {t}) ≤
      (Measure.pi (fun _ : ι => μ)).real (faces ⁻¹' {mode})) →
      Score.MaximumIndependent G (decodeFaces mode G order d vertices signAC) := by
  classical
  let p (b : B) := (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {s₀ b})
  refine ModalTransfer.every_mode μ x₀ L hL f hf ind (ObservationMask.sources support) small ?_
    s₀ best faces (fun t => Score.MaximumIndependent G (decodeFaces t G order d vertices signAC))
    N witness stable hb hb' confine rare ?_
  · intro i x y same j outside
    apply depends j.1 j.2 x y
    intro k hk
    apply same k
    rintro rfl
    exact outside ((ObservationMask.mem_sources ..).2 hk)
  intro t failed I hx
  let table (b : B) := faceTable t (vertices b) (signAC b)
  let obs (b : B) (j : Cell C E b) := cellSign (table b j)
  let U := ObservationMask.missing I support obs
  let s := ObservationMask.value obs
  obtain ⟨x,hx⟩ := hx
  have witnessId : faces x = t := hx.1
  have counts := ObservationMask.counts I support obs loc injective apart
    (fun i _ => small i) (fun i _ => oneBlock i) (position x) (by
      intro b j missing untouched
      have away : ∀ i ∈ support b j, x i ∉ L := fun i hi hlarge => untouched i ((hx.2.2 i).2 hlarge) hi
      obtain ⟨i,hi,near⟩ := lost x hx.2.1 b j away (by simpa [witnessId,obs,table] using missing)
      exact ⟨i,(hx.2.2 i).2 hi,near⟩)
  have fromFaces := DecodedReading.of_faces μ G f p β order d table (faces ⁻¹' {t}) N L I U s
    {b₀} (by simpa using listed) counts.1 counts.2 (by
      intro y hy b j hout
      obtain ⟨observed,clean⟩ := ObservationMask.outside I support obs b j hout
      have idy : faces y = t := hy.1
      exact correct_read y hy.2.1 b j (fun i hi hl => clean i ((hy.2.2 i).2 hl) hi) _
        (by simpa [idy,table,obs] using observed)) (by
      intro b j hj
      exact (ObservationMask.outside I support obs b j hj).1) (by
      intro b j hj x' y eq
      have clean := (ObservationMask.outside I support obs b j hj).2
      exact depends b j _ _ (fun i hi => eq i (fun hi' => clean i hi' hi))) (by
      intro b h
      obtain rfl := Finset.mem_singleton.mp h
      exact gap) failed
  simpa using fromFaces

end MostLikelyDelaunay.FaceTransfer
