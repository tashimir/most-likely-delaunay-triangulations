-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.FailureTransfer
import MostLikelyDelaunay.ReadDecoder
import MostLikelyDelaunay.CandidateDecoding
import MostLikelyDelaunay.DamageCount

open MeasureTheory
open scoped BigOperators

namespace MostLikelyDelaunay.DecodedReading

open BlockLaw NonconstantBlock CandidateDecoding

theorem transported_loss {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [Fintype E]
    {C : V → Type*} [∀ v,Fintype (C v)] [∀ v,DecidableEq (C v)]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : SimpleGraph V) (g : ∀ v, CellTests.LinearCycle (C v)) (d : ∀ v, C v)
    (h : Bridges (Sigma C) E) (lam β : ℝ)
    (state : Ω → Shared (Sigma C) × Private (Sigma C) E)
    (hp : MeasurePreserving state ρ ((sharedLaw μ).prod (privateLaw μ)))
    (cert : Certified μ G g d h lam β) :
    let F := fieldCycles g d (-lam)
    let f := Pattern.readout (CycleMarginals.flatten F) h ∘ state
    ∃ smax, (∀ s, ρ.real (f ⁻¹' {s}) ≤ ρ.real (f ⁻¹' {smax})) ∧
      ∀ s, ¬ LinearDecoding.correct G d s → ρ.real (f ⁻¹' {s}) ≤ (1-β) * ρ.real (f ⁻¹' {smax}) := by
  intro F f
  obtain ⟨smax,best,_⟩ := exists_correct_mode μ G g d h cert
  have eq (s : Sigma C ⊕ E → Bool) : ρ.real (f ⁻¹' {s}) = BlockModes.mass μ F h s :=
    hp.measureReal_preimage ((Pattern.measurable_readout _ h) (measurableSet_singleton s)).nullMeasurableSet
  refine ⟨smax,fun s => (eq s).le.trans ((best s).trans_eq (eq smax).symm),?_⟩
  intro s hs
  rw [eq,eq]
  exact ((cert smax best).2 s hs).2

theorem of_faces {ι X B V : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    [MeasurableSpace X] [Fintype V] [DecidableEq V]
    {C : B → V → Type*} {E : B → Type*} [∀ b v,Fintype (C b v)] [∀ b,Fintype (E b)]
    (μ : Measure X) [IsProbabilityMeasure μ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ∀ b, (ι → X) → (Sigma (C b) ⊕ E b) → Bool) (P : B → ℝ) (β : ℝ)
    (order : List B) (d : ∀ b v, C b v)
    (seen : ∀ b, (Sigma (C b) ⊕ E b) → Bool → Bool → Bool)
    (T N : Set (ι → X)) (L : Set X) (I : Finset ι)
    (U : ∀ b, Finset (Sigma (C b) ⊕ E b)) (s : ∀ b, (Sigma (C b) ⊕ E b) → Bool)
    (K : Finset B) (listed : ∀ b ∈ K, b ∈ order)
    (cell_count : ∑ b, (U b).card ≤ 4*I.card)
    (block_count : (Finset.univ.filter (fun b => 0 < (U b).card)).card ≤ 2*I.card)
    (reads : ∀ x ∈ FailureTransfer.slice T N L I, ∀ b j, j ∉ U b → f b x j = s b j)
    (consistent : ∀ b j, j ∉ U b → ReadDecoder.cellSign (seen b j) = some (s b j))
    (locality : ∀ b j, j ∉ U b → ∀ x y : ι → X, (∀ i, i ∉ I → x i = y i) → f b x j = f b y j)
    (gap : ∀ b ∈ K, ∀ z, ¬LinearDecoding.correct G (d b) z →
      (Measure.pi (fun _ : ι => μ)).real (f b ⁻¹' {z}) ≤ (1-β)*P b)
    (failed : ¬ Score.MaximumIndependent G (ReadDecoder.decode G order d (fun b => ReadDecoder.readBlock (seen b)))) :
    Nonempty (FailureTransfer.Reading μ f P β K.card T N L I) := by
  classical
  let damaged := Finset.univ.filter fun b => 0 < (U b).card
  have complete {b} (h : b ∈ K \ damaged) : (U b).card = 0 := by
    have no := (Finset.mem_sdiff.mp h).2
    simpa [damaged] using no
  refine ⟨⟨U,s,K \ damaged,cell_count,?_,fun _ hb => complete hb,?_,reads,?_⟩⟩
  · exact (Finset.card_le_card_sdiff_add_card (s := K) (t := damaged)).trans (Nat.add_le_add_left block_count _)
  · intro b hb
    have all := Finset.card_eq_zero.mp (complete hb)
    have read := (ReadDecoder.readBlock_eq (seen b) (s b)).2 (fun j => consistent b j (by simp [all]))
    have hin := (Finset.mem_sdiff.mp hb).1
    exact gap b hin _ (ReadDecoder.incorrect_of_failure G order d _ failed (listed b hin) read)
  · intro x y agree
    constructor <;> intro h b j hj
    · exact (locality b j hj x y agree).symm.trans (h b j hj)
    · exact (locality b j hj x y agree).trans (h b j hj)

end MostLikelyDelaunay.DecodedReading
