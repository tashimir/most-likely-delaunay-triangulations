-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SingleGuard
import MostLikelyDelaunay.GraphShape
import MostLikelyDelaunay.DecoderComplexity

set_option maxHeartbeats 1400000
namespace MostLikelyDelaunay.Specification
open SingleSchedule CandidateTemplate Reduction SingleConstruction MeasureTheory
open RadialCorrectness GraphShape GridEdgeListProducer GridSparseLabels DecoderBits
open DecoderFaces BitArithmeticWords

attribute [local irreducible] SingleSchedule.bound SingleSchedule.index SingleSchedule.tolerance
  Enumerated.table Enumerated.sites GraphShape.template GridSparseLabels.names
  SingleGuard.sigma SingleGuard.cent SingleConcreteChart.answer Original.maximum
  DecoderProgram.run DecoderTape.width DecoderOracle.dictionary

theorem no_vertices (raw : List Arc) : (names raw).length=0 ↔ raw=[] := by
  constructor
  · intro h
    have hn:=List.length_eq_zero_iff.mp h
    cases raw with
    | nil => rfl
    | cons a as =>
      have mem: a.1∈names (a::as):=(names_exact _ _).2 ⟨a,.head _,.inl rfl⟩
      simp [hn] at mem
  · rintro rfl; simp [GridSparseLabels.names]

def semantic (F : Constants) (g : Graph) : Instance :=
  if g.raw=[] then empty else SingleGuard.geometric (template g) F

def dictionary (F : Constants) (g : Graph) : List DecoderProgram.Block :=
  if g.raw=[] then [] else DecoderOracle.dictionary (template g)
    (List.finRange (Enumerated.table (bound F g.raw)).length)

def decoding (F : Constants) (g : Graph) (fs : List Face) : Meter (List ℕ) :=
  let ds:=dictionary F g
  DecoderProgram.run (DecoderTape.width fs g.raw ds) fs g.raw ds

theorem analytic (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (g : Graph) : Correct ν g.raw (semantic F g) := by
  unfold semantic
  split
  · next e => exact empty_correct ν ((no_vertices _).2 e)
  · next e =>
    have nz:(names g.raw).length≠0 := mt (no_vertices _).1 e
    exact SingleGuard.nonempty_correct (template g) F ν μ V law tail ac g.degree g.simple
      ⟨0,Nat.pos_of_ne_zero nz⟩

def Answered (F : Constants) (g : Graph) (ν : Measure ℂ) (C k : ℕ) : Prop :=
  ∀ T : Faces (semantic F g).n, Modal ν (semantic F g).centres T →
    ∀ fs : List Face,faceSet fs=T.map (carry (DecoderOracle.number (semantic F g).n)) →
    (fs.map DecoderBits.set).Nodup →
    Original.maximum g.raw (decoding F g fs).val.toFinset ∧
    (decoding F g fs).cost≤C*(bits g+1)^k

attribute [local irreducible] Answered

private theorem combine {raw : List Arc} {a b : Finset ℕ} {t u : ℕ}
    (p : a=b ∧ t≤u) (best : Original.maximum raw b) :
    Original.maximum raw a ∧ t≤u := ⟨p.1.symm ▸ best,p.2⟩

theorem answered (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) :
    ∃ C k : ℕ,∀ (g : Graph) (ν : Measure ℂ),[IsProbabilityMeasure ν] →
      Correct ν g.raw (semantic F g) → Answered F g ν C k := by
  obtain ⟨C,k,time⟩:=DecoderComplexity.modal_decoder F he hc
  refine ⟨C+1,k,?_⟩
  intro g ν _ valid
  unfold Answered
  by_cases e : g.raw=[]
  · have qs : semantic F g=empty := by simp [semantic,e]
    rw [qs] at valid ⊢
    intro T modal fs _ _
    have sem := valid.2.2 T modal
    have q : decoding F g fs=⟨[],1⟩ := by
      simp only [decoding,dictionary,ite_eq_left e]
      unfold DecoderProgram.run; rfl
    rw [q]
    refine ⟨sem,?_⟩
    exact one_le_mul_of_one_le_of_one_le (by omega) (Nat.one_le_pow _ _ (by omega))
  · have qs : semantic F g=SingleGuard.geometric (template g) F := by simp [semantic,e]
    rw [qs] at valid ⊢
    intro T modal fs eq nd
    let A:=template g
    let Q:=SingleGuard.geometric A F
    let o:=List.finRange (Enumerated.table (bound F g.raw)).length
    have p:=time g.raw A g.simple ν Q.centres T modal fs eq nd
    have best:=valid.2.2 T modal
    change Original.maximum g.raw (SingleConcreteChart.answer (cap:=bound F g.raw) A o T) at best
    have timed := combine p best
    simp only [decoding,dictionary,ite_eq_right e]
    exact ⟨timed.1,timed.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

theorem representable {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (y : Fin n → GridCurves.Point)
    {T : Faces n} (modal : Modal ν y T) :
    ∃ fs : List Face,faceSet fs=T.map (carry (DecoderOracle.number n)) ∧
      (fs.map DecoderBits.set).Nodup := by
  obtain ⟨fs,enc,len,_,_⟩:=DecoderEncoding.modal_encoding ν y modal
  refine ⟨fs,enc,?_⟩
  have h : (fs.map DecoderBits.set).toFinset.card=(fs.map DecoderBits.set).length := by
    change (faceSet fs).card=_
    rw [enc,Finset.card_map,List.length_map,len]
  exact List.nodup_iff_length_dedup_eq.mpr h

end MostLikelyDelaunay.Specification
