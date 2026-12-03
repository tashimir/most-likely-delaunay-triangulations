-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.RadialCorrectness
import MostLikelyDelaunay.DecoderComplexity

set_option maxHeartbeats 1200000

namespace MostLikelyDelaunay.ReturnedFaces
open CandidateTemplate SingleSchedule RadialCorrectness Reduction
open GridEdgeListProducer DecoderBits DecoderFaces DecoderTape
open DecoderOracle DecoderProgram SingleConstruction MeasureTheory

attribute [local irreducible] SingleSchedule.bound Enumerated.sites Canonical.template
  Enumerated.table GridSparseLabels.names Prepared.sigma Prepared.cent
  SingleConcreteChart.answer Original.maximum SingleSchedule.index SingleSchedule.tolerance
  IntegerCutoff.compute GridSparseLabelBits.inputBits Reduction.Modal DecoderBits.faceSet
  DecoderTape.width DecoderProgram.run DecoderOracle.dictionary

private theorem transfer {raw : List Arc} {a b : Finset ℕ} {t k : ℕ}
    (pair : a=b ∧ t≤k) (good : Original.maximum raw b) :
    Original.maximum raw a ∧ t≤k :=
  ⟨pair.1.symm ▸ good,pair.2⟩

def order (cap : ℕ) := List.finRange (Enumerated.table cap).length
def size {raw : List Arc} (F : Constants) := (Enumerated.sites raw (bound F raw)).length
def execution {raw : List Arc} (A : Template raw) (F : Constants) (fs : List Face) :=
  let bs := dictionary (cap:=bound F raw) A (order (bound F raw))
  run (width fs raw bs) fs raw bs

def ValidAnswer (raw : List Arc) (A : Template raw) (F : Constants) (ν : Measure ℂ) (C k : ℕ) : Prop :=
  ∀ T : Faces (geometric A F).n,Modal ν (geometric A F).centres T →
  ∀ fs : List Face,faceSet fs=T.map (carry (number (geometric A F).n)) →
  (fs.map DecoderBits.set).Nodup →
  Original.maximum raw (execution A F fs).val.toFinset ∧
    (execution A F fs).cost≤C*(GridSparseLabelBits.inputBits raw+1)^k

private theorem joint (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) :
    ∃ C k,∀ raw : List Arc,∀ A : Template raw, Simple raw →
      ∀ ν : Measure ℂ,[IsProbabilityMeasure ν] → Correct ν raw (geometric A F) → ValidAnswer raw A F ν C k := by
  obtain ⟨C,k,time⟩:=DecoderComplexity.modal_decoder F he hc
  refine ⟨C,k,?_⟩
  intro raw A sim ν _ valid T modal fs enc nd
  let cap:=bound F raw
  let o:=order cap
  have sem := valid.2.2 T modal
  change Original.maximum raw (SingleConcreteChart.answer (cap:=cap) A o T) at sem
  apply transfer (b:=SingleConcreteChart.answer (cap:=cap) A o T)
  · exact time raw A sim ν (geometric A F).centres T modal fs enc nd
  · exact sem

attribute [local irreducible] ValidAnswer

theorem fixed_law (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (cap : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (C k : ℕ),∀ raw : List Arc,∀ (deg : Degree raw) (sim : Simple raw) (plan : Planar raw),
      Fin (GridSparseLabels.names raw).length → ValidAnswer raw (Canonical.template raw deg sim plan) F ν C k := by
  obtain ⟨F,μ,pμ,law,V⟩:=from_law ν hm pos cap radial density tail
  let := pμ
  have ac : ν≪volume := by rw [density];exact withDensity_absolutelyContinuous _ _
  obtain ⟨C,k,time⟩:=joint F V.exponent_pos V.c_pos
  refine ⟨F,C,k,?_⟩
  intro raw deg sim plan v
  let A:=Canonical.template raw deg sim plan
  exact time raw A sim ν (nonempty_correct A F ν μ V law tail ac deg sim v)

end MostLikelyDelaunay.ReturnedFaces
