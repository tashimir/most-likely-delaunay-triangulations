-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.ReplyMachine
import MostLikelyDelaunay.Relative

namespace MostLikelyDelaunay.Recovery
open MeasureTheory WordMachine SingleSchedule ClassesEncoding OraclePrograms Relative
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def graph (w : Word) (hw : Legal w) : GraphShape.Graph :=
  ⟨(decode w).val.1,hw.1,hw.2.1,hw.2.2⟩

def PhysicalSearch (ν : Measure ℂ) (rate : ℕ→ℝ) (F : Constants) (k : ℕ) : Prop :=
  ∃ A b : ℕ, ∀ (w : Word) (hw : Legal w),
    let g:=graph w hw
    let Q:=RepeatedCorrect.semantic F k g
    (execute (AmpAllCode.siteWriter F k) w []).val=QueryWriter.coordList (List.ofFn Q.centres) ∧
    ∀ (r : Word) (fs : List DecoderBits.Face), (FaceWire.decode r).val=some fs →
      reply ν (rate Q.n) Q fs →
      calls (fun _=>fs) (reduction F k g.raw)=1 ∧
      ∃ names : List ℕ,
        (execute (ReplyMachine.recover F k) w r).val=Words.encode names ∧
        Original.maximum g.raw names.toFinset ∧
        (execute (ReplyMachine.recover F k) w r).val.length+
        (execute (ReplyMachine.recover F k) w r).cost≤A*(w.length+r.length+1)^b

attribute [local irreducible] RepeatedConstruction.prepare RepeatedCorrect.semantic OraclePrograms.resume
  Original.maximum AmpAllCode.siteWriter ReplyMachine.recover

theorem from_reduction {ν rate F k C d} (red : ReductionAt ν rate F k C d) : PhysicalSearch ν rate F k := by
  obtain ⟨A,b,time⟩:=WordMachine.cost (ReplyMachine.recover F k)
  refine ⟨A,b,?_⟩
  intro w hw g Q
  have reductionAt:=red g
  have written:=AmpAllCode.geometric_code F k w hw
  constructor
  · exact written.trans (congrArg QueryWriter.coordList reductionAt.1)
  · intro r fs parse qualifies
    let oracle : Oracle:=fun _=>fs
    have qualified:=reductionAt.2.2.2.2.2 oracle qualifies
    exact ⟨qualified.1,_,ReplyMachine.witness_word F k w r hw parse,qualified.2.1,time w r⟩

open scoped DictPrimitives in
private theorem width_le_tally (fs : List DecoderBits.Face) :
    FaceCost.width fs≤DecoderTape.table DecoderTape.tri fs := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    obtain ⟨x,y,z⟩:=f
    change x.bits.length+(y.bits.length+z.bits.length+1)+1+1+FaceCost.width fs ≤
      (x.bits.length+1+(y.bits.length+1+(z.bits.length+1+1)))+1+DecoderTape.table _ fs
    omega

private theorem encoded_size (raw : List GridEdgeListProducer.Arc) (bs : List DecoderProgram.Block)
    (fs : List DecoderBits.Face) :
    (FaceWire.encode fs).length≤2*(OraclePrograms.resume raw bs fs).cost := by
  have tapeCount:=DictTape.evaluated fs raw bs
  have counts : (DictTape.run fs raw bs).val≤(DictTape.run fs raw bs).cost := by
    dsimp only [DictTape.run,DictTapeCount.run,DictTapeCount.plus]
    omega
  rw [tapeCount] at counts
  have w:=width_le_tally fs
  apply (FaceWire.encode_length fs).trans
  apply Nat.mul_le_mul_left
  unfold DecoderTape.width at counts
  unfold OraclePrograms.resume
  change _≤(DictTape.run fs raw bs).cost+
    (DecoderProgram.run (DictTape.run fs raw bs).val fs raw bs).cost+_+1
  omega

def CanonicalTime (ν : Measure ℂ) (rate : ℕ→ℝ) (F : Constants) (k : ℕ) : Prop :=
  ∃ A b : ℕ,∀ (w : Word) (hw : Legal w) (fs : List DecoderBits.Face),
    let Q:=RepeatedCorrect.semantic F k (graph w hw)
    reply ν (rate Q.n) Q fs →
      let q:=execute (AmpAllCode.siteWriter F k) w []
      let z:=execute (ReplyMachine.recover F k) w (FaceWire.encode fs)
      q.val.length+q.cost+(z.val.length+z.cost)≤A*(w.length+1)^b

theorem canonical_time {ν rate F k C d} (red : ReductionAt ν rate F k C d) : CanonicalTime ν rate F k := by
  obtain ⟨a,j,time⟩:=WordMachine.cost (ReplyMachine.recover F k)
  obtain ⟨a',j',query⟩:=WordMachine.cost (AmpAllCode.siteWriter F k)
  obtain ⟨dp,hd⟩:=ClassesEncoding.decode_bound
  let size : FaceCost.P:=.times (.k (2*C)) (FaceCost.powP (.plus dp (.k 1)) d)
  let total : FaceCost.P := .plus (.times (.k a') (FaceCost.powP (.plus .var (.k 1)) j'))
    (.times (.k a) (FaceCost.powP (.plus (.plus .var size) (.k 1)) j))
  obtain ⟨A,b,poly⟩:=total.power
  refine ⟨A,b,?_⟩
  intro w hw fs Q qual
  let g:=graph w hw
  let pkt:=(RepeatedConstruction.prepare F k g.raw).val
  have qualAt:=(red g).2.2.2.2.2 (fun _=>fs) qual
  have cost : (OraclePrograms.resume g.raw pkt.2 fs).cost≤C*(GraphShape.bits g+1)^d := by
    have h:=qualAt.2.2
    change _+1+(OraclePrograms.resume g.raw pkt.2 fs).cost≤_ at h
    omega
  have bits : GraphShape.bits g≤dp.atN w.length := by
    have h:=hd w
    change GridSparseLabelBits.inputBits (decode w).val.1≤_
    change GridSparseLabelBits.inputBits (decode w).val.1+(decode w).val.2.bits.length+1+(decode w).cost≤dp.atN w.length at h
    omega
  have replyBound : (FaceWire.encode fs).length≤size.atN w.length := by
    calc
      _≤2*(OraclePrograms.resume g.raw pkt.2 fs).cost:=encoded_size ..
      _≤2*(C*(dp.atN w.length+1)^d):=Nat.mul_le_mul_left _ (cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right bits 1) _)))
      _=size.atN w.length:=by simp only [size,FaceCost.P.atN,FaceCost.powP_at];ac_rfl
  have physical:=time w (FaceWire.encode fs)
  have bound:=(Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_left replyBound w.length) 1) j))
  apply (Nat.add_le_add (by simpa using query w []) (physical.trans bound)).trans
  simpa only [total,FaceCost.P.atN,FaceCost.powP_at] using poly w.length

theorem decaying_factor (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1) :
    ∃ (F : Constants) (k : ℕ),PhysicalSearch ν (fraction ε) F k ∧ CanonicalTime ν (fraction ε) F k := by
  obtain ⟨F,k,C,d,red⟩:=Relative.decaying_factor ν hm pos upper radial density tail hε lε
  exact ⟨F,k,from_reduction red,canonical_time red⟩

end MostLikelyDelaunay.Recovery
