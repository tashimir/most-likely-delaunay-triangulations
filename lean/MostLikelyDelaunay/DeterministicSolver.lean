-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.DeterministicClass
import MostLikelyDelaunay.RandomizedCollapse

namespace MostLikelyDelaunay.DeterministicSolver
open MeasureTheory FairCoins RandomizedSolver WordMachine MachineModel
open ClassesEncoding OneCallDecision ClassesNative Relative SingleSchedule
open Reduction DecoderBits DeterministicClass

def Deterministic (p : Coded.Algorithm) : Prop := ∀ n,p.randClock.atN n=0

def Approximates (ν : Measure ℂ) (rate : ℕ→ℝ) (p : Coded.Algorithm) : Prop :=
  ∀ {n : ℕ} (y : Fin n→GridCurves.Point),Function.Injective y →
    GenericPosition.general (Finset.univ.image y) → ∀ top : Faces n,Modal ν y top →
    ∃ (fs : List Face) (T : Faces n),((Coded.solver p).execute (List.ofFn y) []).val=some fs ∧
      rate n*probability ν y top≤probability ν y T ∧
      faceSet fs=T.map (DecoderFaces.carry (DecoderOracle.number n)) ∧
      (fs.map DecoderBits.set).Nodup

theorem coins_word {p : Coded.Algorithm} (det : Deterministic p) (xs : List GridCurves.Point)
    (t : Tape (coins (Coded.solver p) xs)) : List.ofFn t=[] :=
  ofFn_eq_nil t (det _)

theorem approximates_iff_guarantee (ν : Measure ℂ) (rate : ℕ→ℝ) {p : Coded.Algorithm}
    (det : Deterministic p) : Approximates ν rate p ↔ RandomizedGuarantee.Guarantee ν rate p := by
  constructor
  · intro h n y inj gen top modal
    obtain ⟨fs,T,e,q,rep,nd⟩:=h y inj gen top modal
    apply (twoThirds_iff_probability _).1
    apply twoThirds_of_forall
    intro t
    refine ⟨fs,T,?_,q,rep,nd⟩
    rw [output,coins_word det]
    exact e
  · intro h n y inj gen top modal
    obtain ⟨t,fs,T,e,q,rep,nd⟩:=((twoThirds_iff_probability _).2 (h y inj gen top modal)).exists_tape
    rw [output,coins_word det] at e
    exact ⟨fs,T,e,q,rep,nd⟩

theorem accurate_of_approximates {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ→ℝ}
    (hr : ∀ n,0≤rate n) {p : Coded.Algorithm} (det : Deterministic p)
    (approx : Approximates ν rate p) : Accurate ν rate (Coded.solver p) :=
  (RandomizedGuarantee.guarantee_iff ν rate hr p).1 ((approximates_iff_guarantee ν rate det).1 approx)

def decider (f : MapCode) (i : GraphCode) : Machine :=
  Compose.machine f.val (OracleAssembly.wrapper i (AmpAllCode.siteWriter i.constants i.degree)
    (ReplyMachine.verifier i.constants i.degree))

theorem decider_exact (f : MapCode) (i : GraphCode) (x r : Word) :
    (execute (decider f i) x r).val.headD false=RandomizedBridge.answer f i x r := by
  unfold decider
  rw [Compose.exact_result]
  exact (OracleAssembly.wrapper_exact i _ _ (execute f.val x []).val r
    (AmpAllCode.geometric_code i.constants i.degree _ (f.property x))
    (ReplyMachine.reply_code i.constants i.degree _ (f.property x))).trans
    (GraphWrapper.source_answer f i x r)

theorem answer_eq (f : MapCode) {F : Constants} {k : ℕ} {p : Coded.Algorithm}
    (det : Deterministic p) (x r : Word) :
    RandomizedBridge.answer f ⟨F,k,p⟩ x r=(run F k (Coded.solver p) (RandomizedBridge.mapped f x) []).val := by
  have zero : RandomizedBridge.seedBits ⟨F,k,p⟩ (RandomizedBridge.mapped f x)=0 := det _
  have out:=Coded.output_val p (packet F k (RandomizedBridge.mapped f x)).val.1 []
  simp only [RandomizedBridge.answer,RandomizedBridge.verifyWord,zero,List.take_zero,run,out]
  rfl

theorem decides {ν : Measure ℂ} {rate : ℕ→ℝ} {F : Constants} {k C d : ℕ}
    (red : ReductionAt ν rate F k C d) {p : Coded.Algorithm} (det : Deterministic p)
    (approx : Accurate ν rate (Coded.solver p)) (f : MapCode) (x : Word) :
    (execute (decider f ⟨F,k,p⟩) x []).val.headD false=true ↔ yes (RandomizedBridge.mapped f x) := by
  rw [decider_exact,answer_eq f det]
  constructor
  · intro h
    by_contra no
    rw [never F k _ _ no] at h
    exact absurd h (by decide)
  · intro hy
    obtain ⟨t,ht⟩:=(Randomized.often ν rate F k C d red _ approx _ hy).exists_tape
    rwa [ofFn_eq_nil t (det _)] at ht

theorem np_eq_p_of_reduction {ν : Measure ℂ} {rate : ℕ→ℝ} {F : Constants} {k C d : ℕ}
    (red : ReductionAt ν rate F k C d) {p : Coded.Algorithm} (det : Deterministic p)
    (approx : Accurate ν rate (Coded.solver p)) (hard : NativeHard basis yes) :
    NativeNP=NativeP := by
  apply Set.Subset.antisymm _ nativeP_subset_nativeNP
  intro L h
  obtain ⟨f,exactly⟩:=hard L h
  exact mem_nativeP_iff.2 ⟨decider f ⟨F,k,p⟩,fun x=>(exactly x).trans (decides red det approx f x).symm⟩

theorem np_eq_p_of_approximates {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ→ℝ}
    (hr : ∀ n,0≤rate n) {F : Constants} {k C d : ℕ} (red : ReductionAt ν rate F k C d)
    {p : Coded.Algorithm} (det : Deterministic p) (approx : Approximates ν rate p)
    (hard : NativeHard basis yes) : NativeNP=NativeP :=
  np_eq_p_of_reduction red det (accurate_of_approximates hr det approx) hard

end MostLikelyDelaunay.DeterministicSolver
