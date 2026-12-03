-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.BoundedEdges
import MostLikelyDelaunay.PrecisionCells
import MostLikelyDelaunay.PrecisionSites
import MostLikelyDelaunay.CompileSelect

namespace MostLikelyDelaunay.CoordinateAssembly
open WordMachine SingleSchedule GridEdgeListProducer IncidenceWriter
open DenseLabels (rankWord)
open CompilePair CompileLists CompileRowBits PrecisionMachine

def placedInput (F : Constants) (d : ℕ) (es : List Arc) : Word :=
  let e:=(RepeatedConstruction.early F d es).val
  pairWord (input (RepeatedMachine.paramInput e)) (pack point (NumericFinish.unscaled F e))

def PlacedCode (F : Constants) (d : ℕ) (p : Machine) : Prop := ∀ raw : List Arc,
  SingleConstruction.Degree raw → SingleConstruction.Simple raw → SingleConstruction.Planar raw →
  dense raw ≠ [] → (execute p (rankWord (dense raw)) []).val=placedInput F d (dense raw)

def measure := Compose.machine PrecisionCells.prep PrecisionHeader.args

theorem measured (e : RepeatedMachine.Early) :
    (execute measure (PrecisionCells.tape e) []).val=input (RepeatedMachine.paramInput e) := by
  rw [measure,Compose.exact_result,PrecisionCells.prep_ok,PrecisionHeader.args_ok,
    RepeatedMachine.paramInput_eq]

def completeArgs := PrecisionWords.mk
    (Compose.machine (Fold.side true) measure) (Fold.side false)

theorem measured_points (e : RepeatedMachine.Early) (pts : Word) :
    (execute completeArgs (pairWord (PrecisionCells.tape e) pts) []).val=
    pairWord (input (RepeatedMachine.paramInput e)) pts := by
  let data:=PrecisionCells.tape e
  have l : (execute (Fold.side true) (pairWord data pts) []).val=data :=
    Fold.halves true data pts
  have r : (execute (Fold.side false) (pairWord data pts) []).val=pts :=
    Fold.halves false data pts
  change (execute completeArgs (pairWord data pts) []).val=_
  rw [completeArgs,PrecisionWords.mk_ok,Compose.exact_result,l,r]
  exact congrArg (fun s=>pairWord s pts) (measured e)

private def emptyTest := Catalogue.machine (.node [true] (.leaf [false]) (.leaf [false]))
private theorem empty_bit (es : List Arc) :
    (execute emptyTest (rankWord es) []).val=CompileUnary.flag (decide (es=[])) := by
  rw [emptyTest,Catalogue.exact_table]
  cases h:rankWord es with
  | nil=>
    have he:=BoundedEdges.read_graph es
    rw [h] at he
    have eq : es=[]:=he.symm
    subst es
    rfl
  | cons b bs=>
    have ne : es≠[]:=by rintro rfl;cases h
    cases b <;> simp [Catalogue.walk,CompileUnary.flag,ne]

def finish (F : Constants) (d : ℕ) (p : Machine) := CompileSelect.choose emptyTest
  (EmptyMachine.fixed (Catalogue.target F d []))
  (Compose.machine p (PrecisionSites.scheduled F))

theorem backend {F d p} (h : PlacedCode F d p) : BoundedEdges.DenseBackend F d (finish F d p) := by
  intro raw deg simple planar
  rw [finish,CompileSelect.selected _ _ _ _ _ (empty_bit (dense raw))]
  by_cases e:dense raw=[]
  · simp [e,EmptyMachine.fixed_ok]
  · simp only [e,decide_false,ite_false,Bool.false_eq_true]
    rw [Compose.exact_result,h raw deg simple planar e,placedInput,PrecisionSites.scheduled_exact]
    unfold Catalogue.target RepeatedConstruction.prepare
    rw [ite_eq_right e]
    exact congrArg QueryWriter.coordList (NumericFinish.finish_sites F _).symm

theorem of_placed_code {F d p} (h : PlacedCode F d p) : ∃ M : Machine,∃ C k : ℕ,∀ w : Word,
    ClassesEncoding.Legal w →
    (execute M w []).val=Catalogue.target F d (ClassesEncoding.decode w).val.1 ∧
    (execute M w []).val.length+(execute M w []).cost≤C*(w.length+1)^k := by
  let M:=Compose.machine FrontBatch.compactEdges (finish F d p)
  obtain ⟨C,k,bound⟩:=WordMachine.cost M
  exact ⟨M,C,k,fun w legal=>⟨BoundedEdges.of_dense_backend (backend h) w legal,
    by simpa using bound w []⟩⟩

theorem bounded_semantic (F : Constants) (d K : ℕ) (ν : MeasureTheory.Measure ℂ)
    [MeasureTheory.IsProbabilityMeasure ν] (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] (valid : Valid F ν μ) :
    ∃ M : Machine,∃ C k : ℕ,∀ (g : GraphShape.Graph) (threshold : ℕ), g.raw.length≤K →
      let w:=ClassesEncoding.encode g.raw threshold
      (execute M w []).val=QueryWriter.coordList (List.ofFn (RepeatedCorrect.semantic F d g).centres) ∧
      (execute M w []).val.length+(execute M w []).cost≤C*(w.length+1)^k := by
  obtain ⟨M,C,k,run⟩:=BoundedEdges.bit_polynomial F d K
  refine ⟨M,C,k,fun g threshold small=>?_⟩
  have parsed:=ClassesEncoding.round_trip g.raw threshold
  have h:=run (ClassesEncoding.encode g.raw threshold) (by simpa only [parsed] using small)
  rw [parsed,RepeatedConstruction.agrees F d ν μ valid g] at h
  exact h

end MostLikelyDelaunay.CoordinateAssembly
