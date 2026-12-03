-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.EllipticLaw
import MostLikelyDelaunay.Constant

set_option maxHeartbeats 2000000
namespace MostLikelyDelaunay.EllipticOutput
open SingleSchedule GraphShape PolynomialBounds FaceCost BitArithmeticWords GridEdgeListProducer
open RepeatedCorrect GeomTable RepeatedSchedule MeasureTheory
open scoped DictPrimitives

open RepeatedConstruction
private theorem header {raw : List Arc} (A : GeomTemplate.Template raw) (b : ℕ) :
    (CycleHeader.fromList (ShapeData.target raw A.D) (scales b)).val=GeomSize.count A b := by
  rw [GeomSize.exact_count]
  change (scales b).length*((CycleHeader.rows _).val+(LayoutBitBound.bridges A.D).length)=_
  rw [scales,List.length_map]
  congr 1
  rw [CycleHeader.rows_exact]
  simp [ShapeData.target,Probability.walk,VisibilityOutline.centres,BarOutline.allCentres,
    LayoutBitBound.bridges,List.length_flatMap,List.map_ofFn,Function.comp_def]

attribute [local irreducible] GeomTable.sites GeomTable.table SingleSchedule.bound
  GraphShape.template GridSparseLabels.names Marked.marks DictOracle.dictionary

theorem agrees (F : Constants) (k : ℕ) (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : EllipticLaw.Valid F M ν μ) (g : Graph) :
    (prepare F k g.raw).val=(List.ofFn (semantic F k g).centres,dictionary F k g) := by
  change _=(Ready.coords (semantic F k g),_)
  by_cases nil : g.raw=[]
  · simp only [prepare,semantic,dictionary,ite_eq_left nil]
    rfl
  · let A:=template g
    let m:=Suitable.budget g.raw
    let b:=bound F g.raw
    let z:=parameters F k g
    let code:=key b z.reps
    let xs:=sites g.raw code
    let rad:ℚ:=RepeatedDictExact.radius (raw:=g.raw) code
    let e₀ : MachineFront.Early:=⟨m,code,ShapeData.target g.raw A.D,
      ((rad,(GeomTable.P g.raw code,S g.raw code)),xs),scales code⟩
    let e : RepeatedMachine.Early:=⟨e₀,z.h⟩
    have ev : (early F k g.raw).val=e := by
      dsimp only [early]
      rw [ScheduleFront.correct F k V.exponent_pos V.c_pos,PrepEarly.evaluated g]
      rfl
    have count : (RepeatedMachine.cellCount e).val=GeomSize.count A code:=header A code
    let v : Fin (GridSparseLabels.names g.raw).length :=
      ⟨0,Nat.pos_of_ne_zero (mt (Specification.no_vertices _).1 nil)⟩
    obtain ⟨hb,_,suitable,_⟩:=V.block g.raw A g.degree g.simple v
    let row:=copyIdx b z.reps ⟨0,positive F k m b⟩ suitable
    let cell : Probability.Cells A.D:=.inl ⟨v,Probability.marked A.D A.contacts v⟩
    have hn' := ((GeomTemplate.chart A row cell).vertex 0).isLt
    have hn : 0<xs.length:=Nat.zero_lt_of_lt hn'
    let τ:=ProbSchedule.tolerance F A code (target z.h)
    let s:=ProbSchedule.index F g.raw code
    let σ:=RepeatedGuard.sigma g.raw code s τ
    have scalars : (RepeatedMachine.parameters F e).val=(σ,τ) := by
      unfold RepeatedMachine.parameters
      rw [RepeatedMachine.paramInput_eq,count]
      exact ScheduleParams.correct F m (GeomSize.count A code) xs.length (width xs) code z.h
        V.tail_pos hn hb
    have tabs : (RepeatedMachine.tables e).val=(DictOracle.dictionary A (List.finRange (table code).length),
        Marked.marks A code):=PrepDict.evaluated A code
    simp only [prepare,semantic,dictionary,ite_eq_right nil]
    change (RepeatedMachine.finish F (early F k g.raw).val).val=_
    rw [ev]
    change (GeometryMarkedProgram.program.val (RepeatedMachine.finalInput e (RepeatedMachine.parameters F e).val
      (RepeatedMachine.tables e).val.2),(RepeatedMachine.tables e).val.1)=_
    rw [tabs,scalars]
    exact Prod.ext (RepeatedGuard.coordinates A code s τ) rfl

open GridSparseLabels ProbSemantic Reduction RadialCorrectness
theorem analytic (F : Constants) (k : ℕ) (ratio : ℕ→ℝ) (fits : Supports F k ratio)
    (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] [IsProbabilityMeasure (ν.map M)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : EllipticLaw.Valid F M ν μ)
    (nonempty_case : ∀ {raw : List Arc} (A : GeomTemplate.Template raw) (r : ℕ) (c : ℚ),
      SingleConstruction.Degree raw → SingleConstruction.Simple raw → Fin (names raw).length →
      0<c → c≤1 → Real.log (1/(c:ℝ))+4≤(r:ℝ)*(beta F raw:ℝ) →
      ProbSemantic.Correct (ν.map M) raw (c:ℝ)
        (ProbSemantic.geometric F A (key (bound F raw) r) c))
    (g : Graph) : ProbSemantic.Correct (ν.map M) g.raw (ratio (semantic F k g).n) (semantic F k g) := by
  unfold semantic
  split
  · next h =>
    have e:=empty_correct (ν.map M) ((Specification.no_vertices _).2 h)
    obtain ⟨T,m⟩:=exists_mode (ν.map M) empty.centres
    exact ⟨e.1,e.2.1,fun _ _=>e.2.2 T m⟩
  · next h =>
    let A:=template g
    let m:=Suitable.budget g.raw
    let b:=bound F g.raw
    let p:=parameters F k g
    let v:Fin (names g.raw).length:=⟨0,Nat.pos_of_ne_zero (mt (Specification.no_vertices _).1 h)⟩
    obtain ⟨hb,_,_,_⟩:=V.block g.raw A g.degree g.simple v
    have hc:=ScheduleParams.target_positive p.h
    have half:=ScheduleParams.target_half (ScheduleFront.exponent_pos F k m b)
    have good:=nonempty_case A p.reps (target p.h) g.degree g.simple v hc
      (half.trans (by norm_num)) (repeat_budget F k m b hb)
    let Q:=geometric F A (code F k g) (target p.h)
    have size : Q.n≤12*p.reps*cellsBound m b+4 := by
      have size:=GeomSize.replicated_sites_le A b p.reps
      have cn:=RepeatedSchedule.count_le A b
      have mul:=Nat.mul_le_mul_left (8*p.reps) cn
      change (sites g.raw (key b p.reps)).length≤_
      rw [←Nat.mul_assoc] at size
      have coeff:=Nat.mul_le_mul_right (cellsBound m b) (Nat.mul_le_mul_right p.reps (by decide : 8≤12))
      exact size.trans (Nat.add_le_add_right (mul.trans coeff) 4)
    have le:=fits m b Q.n size
    refine ⟨good.1,good.2.1,fun T qualified=>good.2.2 T (fun u=>?_ )⟩
    exact (mul_le_mul_of_nonneg_right le measureReal_nonneg).trans (qualified u)

open Relative ProbMode DecoderBits DecoderFaces OraclePrograms
attribute [local irreducible] RepeatedConstruction.prepare RepeatedCorrect.semantic RepeatedCorrect.dictionary
  Original.maximum DecoderProgram.run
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

theorem fixed (F : Constants) (k : ℕ) (rate : ℕ→ℝ) (positive : ∀n,0<rate n) (fits : Supports F k rate)
    (M : ℂ ≃L[ℝ] ℂ) (ν : Measure ℂ) [IsProbabilityMeasure ν] [IsProbabilityMeasure (ν.map M)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : EllipticLaw.Valid F M ν μ)
    (nonempty_case : ∀ {raw : List Arc} (A : GeomTemplate.Template raw) (r : ℕ) (c : ℚ),
      SingleConstruction.Degree raw → SingleConstruction.Simple raw → Fin (names raw).length →
      0<c → c≤1 → Real.log (1/(c:ℝ))+4≤(r:ℝ)*(beta F raw:ℝ) →
      ProbSemantic.Correct (ν.map M) raw (c:ℝ)
        (ProbSemantic.geometric F A (key (bound F raw) r) c)) :
    ∃ C d : ℕ, ReductionAt (ν.map M) rate F k C d := by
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
  have same:=EllipticOutput.agrees F k M ν μ V g
  have good:=EllipticOutput.analytic F k rate fits M ν μ V nonempty_case g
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
  obtain ⟨_,_,_,_,small⟩:=encode_qualified (ν.map M) Q.centres (positive Q.n) qual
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

end MostLikelyDelaunay.EllipticOutput
