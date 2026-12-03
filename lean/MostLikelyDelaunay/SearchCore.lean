-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Recovery
import MostLikelyDelaunay.RadialHardness

namespace MostLikelyDelaunay.SearchCore
open MeasureTheory WordMachine SingleSchedule ClassesEncoding OraclePrograms Relative
open Recovery

def GenericQuery (F : Constants) (k : ℕ) : Prop :=
  ∀ (w : Word) (hw : Legal w), let Q:=RepeatedCorrect.semantic F k (graph w hw)
    Function.Injective Q.centres ∧ GenericPosition.general (Finset.univ.image Q.centres)

theorem of_reduction {ν : Measure ℂ} {rate : ℕ→ℝ} {F : Constants} {k C d : ℕ}
    (red : ReductionAt ν rate F k C d) :
    PhysicalSearch ν rate F k ∧ CanonicalTime ν rate F k ∧ GenericQuery F k := by
  refine ⟨from_reduction red,canonical_time red,fun w hw=>?_⟩
  exact ⟨(red (graph w hw)).2.1,(red (graph w hw)).2.2.1⟩

theorem reply_one_iff (ν : Measure ℂ) (Q : RadialCorrectness.Instance) (fs : List DecoderBits.Face) :
    reply ν 1 Q fs ↔ RadialHardness.ModalReply ν Q fs := by
  constructor
  · rintro ⟨T,q,e,nd⟩
    exact ⟨T,fun u=>by simpa only [one_mul] using q u,e,nd⟩
  · rintro ⟨T,m,e,nd⟩
    exact ⟨T,fun u=>by simpa only [one_mul] using m u,e,nd⟩

def ModalSearch (ν : Measure ℂ) (F : Constants) (k : ℕ) : Prop :=
  ∃ A b : ℕ, ∀ (w : Word) (hw : Legal w),
    let g:=graph w hw
    let Q:=RepeatedCorrect.semantic F k g
    (execute (AmpAllCode.siteWriter F k) w []).val=QueryWriter.coordList (List.ofFn Q.centres) ∧
    ∀ (r : Word) (fs : List DecoderBits.Face), (FaceWire.decode r).val=some fs →
      RadialHardness.ModalReply ν Q fs →
      calls (fun _=>fs) (reduction F k g.raw)=1 ∧
      ∃ names : List ℕ,
        (execute (ReplyMachine.recover F k) w r).val=Words.encode names ∧
        Original.maximum g.raw names.toFinset ∧
        (execute (ReplyMachine.recover F k) w r).val.length+
        (execute (ReplyMachine.recover F k) w r).cost≤A*(w.length+r.length+1)^b

def ModalTime (ν : Measure ℂ) (F : Constants) (k : ℕ) : Prop :=
  ∃ A b : ℕ,∀ (w : Word) (hw : Legal w) (fs : List DecoderBits.Face),
    let Q:=RepeatedCorrect.semantic F k (graph w hw)
    RadialHardness.ModalReply ν Q fs →
      let q:=execute (AmpAllCode.siteWriter F k) w []
      let z:=execute (ReplyMachine.recover F k) w (FaceWire.encode fs)
      q.val.length+q.cost+(z.val.length+z.cost)≤A*(w.length+1)^b

theorem modal_search {ν : Measure ℂ} {F : Constants} {k : ℕ} :
    PhysicalSearch ν (fun _=>1) F k ↔ ModalSearch ν F k := by
  constructor
  · rintro ⟨A,b,h⟩
    refine ⟨A,b,fun w hw=>⟨(h w hw).1,fun r fs parse m=>?_⟩⟩
    exact (h w hw).2 r fs parse ((reply_one_iff ν _ fs).2 m)
  · rintro ⟨A,b,h⟩
    refine ⟨A,b,fun w hw=>⟨(h w hw).1,fun r fs parse q=>?_⟩⟩
    exact (h w hw).2 r fs parse ((reply_one_iff ν _ fs).1 q)

theorem modal_time {ν : Measure ℂ} {F : Constants} {k : ℕ} :
    CanonicalTime ν (fun _=>1) F k ↔ ModalTime ν F k := by
  constructor
  · rintro ⟨A,b,h⟩
    refine ⟨A,b,fun w hw fs m=>?_⟩
    exact h w hw fs ((reply_one_iff ν _ fs).2 m)
  · rintro ⟨A,b,h⟩
    refine ⟨A,b,fun w hw fs q=>?_⟩
    exact h w hw fs ((reply_one_iff ν _ fs).1 q)

theorem canonical_reply {ν : Measure ℂ} {rate : ℕ→ℝ} {F : Constants} {k : ℕ}
    (s : PhysicalSearch ν rate F k) (t : CanonicalTime ν rate F k) :
    ∃ A b : ℕ, ∀ (w : Word) (hw : Legal w) (fs : List DecoderBits.Face),
      let g:=graph w hw
      let Q:=RepeatedCorrect.semantic F k g
      reply ν (rate Q.n) Q fs →
        let q:=execute (AmpAllCode.siteWriter F k) w []
        let z:=execute (ReplyMachine.recover F k) w (FaceWire.encode fs)
        q.val=QueryWriter.coordList (List.ofFn Q.centres) ∧
        (∃ names : List ℕ, z.val=Words.encode names ∧ Original.maximum g.raw names.toFinset) ∧
        q.val.length+q.cost+(z.val.length+z.cost)≤A*(w.length+1)^b := by
  obtain ⟨_,_,search⟩:=s
  obtain ⟨A,b,time⟩:=t
  refine ⟨A,b,fun w hw fs qual=>⟨(search w hw).1,?_,time w hw fs qual⟩⟩
  obtain ⟨_,names,word,best,_⟩:=(search w hw).2 _ fs (FaceWire.round_trip fs) qual
  exact ⟨names,word,best⟩

end MostLikelyDelaunay.SearchCore
