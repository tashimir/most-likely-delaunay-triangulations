-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RepeatedConstruction
import MostLikelyDelaunay.ReplyTime
import MostLikelyDelaunay.Qualifies
import MostLikelyDelaunay.ScheduleConstant

set_option maxHeartbeats 1600000
namespace MostLikelyDelaunay.Relative
open SingleSchedule Reduction RadialCorrectness DecoderBits DecoderFaces
open ProbMode GraphShape PolynomialBounds MeasureTheory FaceCost OraclePrograms GridEdgeListProducer
open RepeatedCorrect RepeatedConstruction
open scoped DictPrimitives

def reduction (F : Constants) (k : ℕ) (raw : List Arc) : Program 1 :=
  let p:=prepare F k raw
  .ask (p.cost+CompletionBudget.siteBits p.val.1) p.val.1 (fun fs=>.done (resume raw p.val.2 fs))

attribute [local irreducible] RepeatedConstruction.prepare RepeatedCorrect.semantic RepeatedCorrect.dictionary
  Original.maximum GeomTable.table GeomTable.sites DecoderProgram.run
  GraphShape.template

private theorem decoded (F : Constants) (k : ℕ) (g : Graph)
    (T : Faces (semantic F k g).n) (fs : List Face)
    (enc : faceSet fs=T.map (carry (DecoderOracle.number (semantic F k g).n))) :
    (resume g.raw (dictionary F k g) fs).val.toFinset=(semantic F k g).decode T := by
  revert T
  by_cases e:g.raw=[]
  · have qs : semantic F k g=empty := by simp only [semantic,ite_eq_left e]
    rw [qs]
    simp only [dictionary,ite_eq_left e]
    intro T _
    dsimp only [resume]
    rw [DecoderProgram.run]
    rfl
  · have qs : semantic F k g=ProbSemantic.geometric F (template g) (code F k g) (RepeatedSchedule.target (parameters F k g).h) := by simp only [semantic,ite_eq_right e]
    rw [qs]
    simp only [dictionary,ite_eq_right e]
    intro T he
    dsimp only [resume]
    rw [DictTape.evaluated]
    exact (DictOracle.decode (template g) g.simple (List.finRange (GeomTable.table (code F k g)).length) T fs he).1

def ReductionAt (ν : Measure ℂ) (rate : ℕ→ℝ) (F : Constants) (k C d : ℕ) : Prop :=
  ∀ g : Graph, let p:=prepare F k g.raw
    let Q:=semantic F k g
    p.val.1=List.ofFn Q.centres ∧ Function.Injective Q.centres ∧
    GenericPosition.general (Finset.univ.image Q.centres) ∧ width p.val+p.cost≤C*(bits g+1)^d ∧
    (∀ T : Faces Q.n,qualifies ν Q.centres (rate Q.n) T → Original.maximum g.raw (Q.decode T)) ∧
    ∀ o : Oracle,reply ν (rate Q.n) Q (o p.val.1) →
      let prog:=reduction F k g.raw
      calls o prog=1 ∧ Original.maximum g.raw (evaluate o prog).val.toFinset ∧
      (evaluate o prog).cost≤C*(bits g+1)^d

theorem fixed (F : Constants) (k : ℕ) (rate : ℕ→ℝ) (positive : ∀n,0<rate n) (fits : Supports F k rate)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Valid F ν μ) (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume) :
    ∃ C d : ℕ, ReductionAt ν rate F k C d := by
  let pkt (g:Graph):=prepare F k g.raw
  let w (g:Graph):=width (pkt g).val+(pkt g).cost
  have W : Bound bits w:=RepeatedConstruction.polynomial F k
  obtain ⟨a,j,dictCost⟩:=ReplyTime.polynomial
  let size:=((input bits).add W).add (const bits 1)
  let dec:=(const bits a).mul (size.applyP (powP .var j))
  let total:=(((const bits 10).mul W).add dec).add (const bits 2)
  obtain ⟨C,d,poly⟩:=total.power
  refine ⟨C,d,fun g=>?_⟩
  let Q:=semantic F k g
  let p:=pkt g
  have same:=agrees F k ν μ V g
  have good:=analytic F k rate fits ν μ V law tail ac g
  have budget : 10*w g+a*(bits g+w g+1)^j+2≤C*(bits g+1)^d := by
    simpa only [total,dec,size,P.atN,powP_at] using poly g
  refine ⟨congrArg Prod.fst same,good.1,good.2.1,(show w g≤_ by omega),good.2.2,?_⟩
  rintro o ⟨T,qual,enc,nd⟩
  let fs:=o p.val.1
  have nQ : Q.n=p.val.1.length := by
    change (semantic F k g).n=(prepare F k g.raw).val.1.length
    rw [same,List.length_ofFn]
  have widthEq : width p.val.1+width p.val.2+1+p.cost=w g := rfl
  have ds : p.val.2=dictionary F k g:=congrArg Prod.snd same
  obtain ⟨_,_,_,_,small⟩:=encode_qualified ν Q.centres (positive Q.n) qual
  have nBound : Q.n≤width p.val.1:=nQ.trans_le (length_le_width _)
  have t:=dictCost T small fs enc nd g.raw p.val.2
  have t' : (resume g.raw p.val.2 fs).cost≤a*(bits g+w g+1)^j :=
    t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show Q.n+GridSparseLabelBits.inputBits g.raw+width p.val.2+1≤bits g+w g+1 by
      change Q.n+bits g+width p.val.2+1≤_;omega) j))
  have out : (resume g.raw p.val.2 fs).val.toFinset=Q.decode T := by rw [ds];exact decoded F k g T fs enc
  have wire:=CompletionBudget.output_length p.val.1
  refine ⟨calls_eq o _,out ▸ good.2.2 T qual,?_⟩
  change p.cost+CompletionBudget.siteBits p.val.1+1+(resume g.raw p.val.2 fs).cost≤_
  omega

theorem decaying_factor (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) {ε : ℝ} (hε : 0<ε) (lε : ε<1) :
    ∃ (F : Constants) (k C d : ℕ),ReductionAt ν (fraction ε) F k C d := by
  obtain ⟨F,μ,prob,law,V⟩:=from_law ν hm pos upper radial density tail
  let :=prob
  obtain ⟨k,_,hk⟩:=RepeatedSchedule.choose_degree hε lε
  have ac:ν≪volume:=by rw [density];exact withDensity_absolutelyContinuous _ _
  exact ⟨F,k,fixed F k _ (fun n=>Real.rpow_pos_of_pos (by norm_num) _) (hk F) ν μ V law tail ac⟩

end MostLikelyDelaunay.Relative
