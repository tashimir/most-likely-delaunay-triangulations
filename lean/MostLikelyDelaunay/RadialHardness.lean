-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.Total

namespace MostLikelyDelaunay.RadialHardness
open SingleSchedule Reduction DecoderBits DecoderFaces RadialCorrectness
open Preprocessing Specification OraclePrograms GraphShape GridEdgeListProducer
open MeasureTheory FaceCost
open scoped DictPrimitives

attribute [local irreducible] Preprocessing.prepare Specification.semantic
  GraphShape.template Original.maximum Reduction.Modal

def ModalReply (ν : Measure ℂ) (Q : Instance) (fs : List Face) : Prop :=
  ∃ T : Faces Q.n,Modal ν Q.centres T ∧
    faceSet fs=T.map (carry (DecoderOracle.number Q.n)) ∧ (fs.map DecoderBits.set).Nodup

theorem encode_mode {n : ℕ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (y : Fin n→GridCurves.Point)
    (T : Faces n) (modal : Modal ν y T) :
    ∃ fs : List Face,faceSet fs=T.map (carry (DecoderOracle.number n)) ∧
      (fs.map DecoderBits.set).Nodup := representable ν y modal

theorem answer_exists (ν : Measure ℂ) [IsProbabilityMeasure ν] (Q : Instance) :
    ∃ fs,ModalReply ν Q fs := by
  obtain ⟨T,h⟩:=exists_mode ν Q.centres
  obtain ⟨fs,enc,nd⟩:=encode_mode ν Q.centres T h
  exact ⟨fs,T,h,enc,nd⟩

theorem radial_one_call_reduction (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {f : ℂ→ℝ} (hm : Measurable f) (pos : ∀ z,0≤f z) {K : ℝ} (upper : ∀ z,f z≤K)
    (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (C k : ℕ),∀ g : Graph,
      let p:=prepare F g.raw
      let Q:=semantic F g
      p.val.1=List.ofFn Q.centres ∧ Function.Injective Q.centres ∧
      GenericPosition.general (Finset.univ.image Q.centres) ∧
      width p.val+p.cost≤C*(bits g+1)^k ∧
      ∀ oracle : Oracle,ModalReply ν Q (oracle p.val.1) →
        let prog:=reduction F g.raw
        calls oracle prog=1 ∧ Original.maximum g.raw (evaluate oracle prog).val.toFinset ∧
        (evaluate oracle prog).cost≤C*(bits g+1)^k := by
  obtain ⟨F,μ,hμ,law,V⟩:=from_law ν hm pos upper radial density tail
  let :=hμ
  have ac : ν≪volume:=by rw [density];exact withDensity_absolutelyContinuous _ _
  obtain ⟨A,d,prep⟩:=(polynomial F).power
  obtain ⟨B,j,endToEnd⟩:=Total.fixed F ν μ V law tail ac
  let b (g:Graph):=bits g+1
  let both:FaceCost.P:=.plus (.times (.k A) (powP (.plus .var (.k 1)) d))
    (.times (.k B) (powP (.plus .var (.k 1)) j))
  obtain ⟨C,k,wide⟩:=both.power
  have major (g:Graph) : A*b g^d+B*b g^j≤C*b g^k := by
    simpa only [both,FaceCost.P.atN,powP_at,b] using wide (bits g)
  refine ⟨F,C,k,fun g=>?_⟩
  let Q:=semantic F g
  let p:=prepare F g.raw
  have e:=Ready.agrees F ν μ V g
  have good:=analytic F ν μ V law tail ac g
  refine ⟨congrArg Prod.fst e,good.1,good.2.1,(prep g).trans ((Nat.le_add_right _ _).trans (major g)),?_⟩
  rintro o ⟨T,m,enc,nd⟩
  obtain ⟨best,time⟩:=endToEnd g T m (o p.val.1) enc nd
  exact ⟨single F g.raw o,best,time.trans ((Nat.le_add_left _ _).trans (major g))⟩

end MostLikelyDelaunay.RadialHardness
