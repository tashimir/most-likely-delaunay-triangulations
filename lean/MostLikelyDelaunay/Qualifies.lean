-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.ProbReply
import MostLikelyDelaunay.RadialCorrectness

namespace MostLikelyDelaunay.Relative
open Reduction RadialCorrectness DecoderBits DecoderFaces ProbMode MeasureTheory

noncomputable def fraction (ε : ℝ) (n : ℕ) : ℝ := 2 ^ (-((n:ℝ)^(1-ε)))

noncomputable def probability {n : ℕ} (ν : Measure ℂ) (y : Fin n→GridCurves.Point) (T : Faces n) :=
  (Measure.pi (fun _ : Fin n=>ν)).real ((observed y) ⁻¹' {T})

def qualifies {n : ℕ} (ν : Measure ℂ) (y : Fin n→GridCurves.Point) (rate : ℝ) (T : Faces n) :=
  Qualified (Measure.pi (fun _ : Fin n=>ν)) rate (observed y) T

def reply (ν : Measure ℂ) (rate : ℝ) (Q : Instance) (fs : List Face) : Prop :=
  ∃ T : Faces Q.n, qualifies ν Q.centres rate T ∧
    faceSet fs=T.map (carry (DecoderOracle.number Q.n)) ∧ (fs.map DecoderBits.set).Nodup

theorem relative_to_maximum {n : ℕ} (ν : Measure ℂ) (y : Fin n→GridCurves.Point) {rate : ℝ}
    (hr : 0≤rate) {top : Faces n} (mode : Modal ν y top) (T : Faces n) :
    qualifies ν y rate T ↔ rate*probability ν y top≤probability ν y T :=
  ProbReply.iff_best _ _ hr mode T

theorem encode_qualified {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (y : Fin n→GridCurves.Point)
    {rate : ℝ} (hr : 0<rate) {T : Faces n} (ok : qualifies ν y rate T) :
    ∃ fs : List Face, faceSet fs=T.map (carry (DecoderOracle.number n)) ∧
      (fs.map DecoderBits.set).Nodup ∧ fs.length=T.card ∧ T.card≤n.choose 3 := by
  obtain ⟨fs,e,len,small,_⟩:=ProbReply.qualified_encoding ν y hr ok
  refine ⟨fs,e,?_,len,len ▸ small⟩
  apply List.nodup_iff_length_dedup_eq.mpr
  have card : (fs.map DecoderBits.set).toFinset.card=(fs.map DecoderBits.set).length := by
    change (faceSet fs).card=_
    rw [e,Finset.card_map,List.length_map,len]
  exact card

theorem answer_exists (ν : Measure ℂ) [IsProbabilityMeasure ν] (Q : Instance) {rate : ℝ} (h : 0<rate) (upper : rate≤1) :
    ∃ fs,reply ν rate Q fs := by
  obtain ⟨T,m⟩:=exists_mode ν Q.centres
  have qual : qualifies ν Q.centres rate T := (relative_to_maximum ν Q.centres h.le m T).2
    ((mul_le_mul_of_nonneg_right upper measureReal_nonneg).trans_eq (one_mul _))
  obtain ⟨fs,e,nd,_⟩:=encode_qualified ν Q.centres h qual
  exact ⟨fs,T,qual,e,nd⟩

end MostLikelyDelaunay.Relative
