-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.HardnessCore
import MostLikelyDelaunay.SearchCore
import MostLikelyDelaunay.CompletionDecoding

namespace MostLikelyDelaunay.HardnessSearch
open MeasureTheory WordMachine ClassesEncoding SingleSchedule DecoderBits
open ClassesNative HardnessCore
open Recovery (PhysicalSearch CanonicalTime graph)
open SearchCore (GenericQuery)

def Generic {n : ℕ} (y : Fin n → GridCurves.Point) : Prop :=
  Function.Injective y ∧ GenericPosition.general (Finset.univ.image y)

def Acceptable (ν : Measure ℂ) (c : ℝ) {n : ℕ} (y : Fin n → GridCurves.Point) (fs : List Face) : Prop :=
  ∃ T : Reduction.Faces n, Relative.qualifies ν y c T ∧
    faceSet fs=T.map (DecoderFaces.carry (DecoderOracle.number n)) ∧ (fs.map set).Nodup

def MostProbable (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) (fs : List Face) : Prop :=
  ∃ T : Reduction.Faces n, Reduction.Modal ν y T ∧
    faceSet fs=T.map (DecoderFaces.carry (DecoderOracle.number n)) ∧ (fs.map set).Nodup

def Search (ν : Measure ℂ) (rate : ℕ→ℝ) : Relation := fun q r=>
  ∃ (n : ℕ) (y : Fin n → GridCurves.Point) (fs : List Face),
    q=QueryWriter.coordList (List.ofFn y) ∧ Generic y ∧
    (FaceWire.decode r).val=some fs ∧ Acceptable ν (rate n) y fs

def ModeSearch (ν : Measure ℂ) : Relation := fun q r=>
  ∃ (n : ℕ) (y : Fin n → GridCurves.Point) (fs : List Face),
    q=QueryWriter.coordList (List.ofFn y) ∧ Generic y ∧
    (FaceWire.decode r).val=some fs ∧ MostProbable ν y fs

theorem coordList_injective : Function.Injective QueryWriter.coordList := by
  intro ps qs e
  have h:=congrArg (fun q=>(execute (TMTable.compile QueryWriter.serializer.control 44) q []).val) e
  simp only [QueryWriter.native_query,QueryWire.write_val] at h
  exact (CompletionDecoding.tape_pair_injective (cs:=[]) (ds:=[]) (congrArg (·++CompletionBudget.tape []) h)).1

theorem query_injective {n m : ℕ} {y : Fin n → GridCurves.Point} {z : Fin m → GridCurves.Point}
    (e : QueryWriter.coordList (List.ofFn y)=QueryWriter.coordList (List.ofFn z)) :
    (⟨n,y⟩ : Σ n, Fin n → GridCurves.Point)=⟨m,z⟩ :=
  List.ofFn_inj'.mp (coordList_injective e)

private theorem transport {n m : ℕ} {y : Fin n → GridCurves.Point} {z : Fin m → GridCurves.Point}
    (e : (⟨n,y⟩ : Σ n, Fin n → GridCurves.Point)=⟨m,z⟩) {P : (n : ℕ) → (Fin n → GridCurves.Point) → Prop}
    (h : P n y) : P m z := by
  cases e
  exact h

theorem acceptable_one_iff (ν : Measure ℂ) {n : ℕ} (y : Fin n → GridCurves.Point) (fs : List Face) :
    Acceptable ν 1 y fs ↔ MostProbable ν y fs :=
  SearchCore.reply_one_iff ν ⟨n,y,fun _=>∅⟩ fs

theorem modeSearch_eq (ν : Measure ℂ) : ModeSearch ν=Search ν (fun _=>1) := by
  funext q r
  apply propext
  constructor
  · rintro ⟨n,y,fs,e,gen,parse,m⟩
    exact ⟨n,y,fs,e,gen,parse,(acceptable_one_iff ν y fs).2 m⟩
  · rintro ⟨n,y,fs,e,gen,parse,a⟩
    exact ⟨n,y,fs,e,gen,parse,(acceptable_one_iff ν y fs).1 a⟩

private theorem encode_injective : Function.Injective Words.encode := fun a b e=>
  Option.some.inj ((Words.read_encode a).symm.trans
    ((congrArg (fun w=>(Words.read w).val) e).trans (Words.read_encode b)))

private theorem length_le_cost (p : Machine) (x r : Word) : r.length≤(execute p x r).cost := by
  simp only [execute]
  omega

theorem source_one_call {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ→ℝ}
    (pos : ∀ n,0<rate n) (le : ∀ n,rate n≤1) {F : Constants} {k : ℕ}
    (s : PhysicalSearch ν rate F k) (t : CanonicalTime ν rate F k) (g : GenericQuery F k) :
    SourceOneCall (Search ν rate) := by
  obtain ⟨_,_,search⟩:=s
  obtain ⟨A,b,time⟩:=t
  refine ⟨AmpAllCode.siteWriter F k,ReplyMachine.verifier F k,A,b,fun w hw=>⟨?_,?_⟩⟩
  · let Q:=RepeatedCorrect.semantic F k (graph w hw)
    obtain ⟨fs,rep⟩:=Relative.answer_exists ν Q (pos Q.n) (le Q.n)
    refine ⟨FaceWire.encode fs,
      ⟨Q.n,Q.centres,fs,(search w hw).1,g w hw,FaceWire.round_trip fs,rep⟩,?_⟩
    have h:=time w hw fs rep
    have c:=length_le_cost (ReplyMachine.recover F k) w (FaceWire.encode fs)
    dsimp only at h
    omega
  · rintro r ⟨n,y,fs,same,-,parse,acc⟩
    let Q:=RepeatedCorrect.semantic F k (graph w hw)
    have rep : Relative.reply ν (rate Q.n) Q fs :=
      transport (P:=fun n y=>Acceptable ν (rate n) y fs) (query_injective (same.symm.trans (search w hw).1)) acc
    obtain ⟨-,names,word,best,-⟩:=(search w hw).2 r fs parse rep
    have e:=encode_injective (word.symm.trans (ReplyMachine.witness_word F k w r hw parse))
    subst e
    rw [ReplyMachine.exact_word F k w r hw,parse]
    change (Verify.check (decode w).val.1 (decode w).val.2 (OraclePrograms.resume (decode w).val.1
      (RepeatedConstruction.prepare F k (decode w).val.1).val.2 fs).val).val=true ↔ _
    exact ⟨Verify.sound _ _ _,Verify.complete _ _ _ best⟩

theorem search_hard {ν : Measure ℂ} [IsProbabilityMeasure ν] {rate : ℕ→ℝ}
    (pos : ∀ n,0<rate n) (le : ∀ n,rate n≤1) {F : Constants} {k : ℕ}
    (s : PhysicalSearch ν rate F k) (t : CanonicalTime ν rate F k) (g : GenericQuery F k)
    (hard : NativeHard MachineModel.basis OneCallDecision.yes) : SearchHard (Search ν rate) :=
  compose hard (source_one_call pos le s t g)

theorem mode_search_hard {ν : Measure ℂ} [IsProbabilityMeasure ν] {F : Constants} {k : ℕ}
    (s : SearchCore.ModalSearch ν F k) (t : SearchCore.ModalTime ν F k)
    (g : GenericQuery F k) (hard : NativeHard MachineModel.basis OneCallDecision.yes) :
    SearchHard (ModeSearch ν) := by
  rw [modeSearch_eq]
  exact search_hard (fun _=>one_pos) (fun _=>le_rfl) (SearchCore.modal_search.2 s)
    (SearchCore.modal_time.2 t) g hard

end MostLikelyDelaunay.HardnessSearch
