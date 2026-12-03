-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.RepeatedMachine
import MostLikelyDelaunay.PrepEarly
import MostLikelyDelaunay.PrepDict
import MostLikelyDelaunay.RepeatedCorrect
import MostLikelyDelaunay.Ready

namespace MostLikelyDelaunay.RepeatedConstruction
open SingleSchedule GraphShape PolynomialBounds FaceCost BitArithmeticWords GridEdgeListProducer
open RepeatedCorrect GeomTable RepeatedSchedule MeasureTheory
open scoped DictPrimitives

def early (F : Constants) (k : ℕ) (raw : List Arc) : Meter RepeatedMachine.Early :=
  let x:=ScheduleFront.run F k raw
  let y:=PrepEarly.run raw x.val.m x.val.cap x.val.reps
  ⟨⟨y.val,x.val.h⟩,x.cost+y.cost+1⟩

def prepare (F : Constants) (k : ℕ) (raw : List Arc) : Meter RepeatedMachine.Packet :=
  if raw=[] then ⟨Preprocessing.emptyPacket,width Preprocessing.emptyPacket+1⟩ else
    let x:=early F k raw
    let y:=RepeatedMachine.finish F x.val
    ⟨y.val,x.cost+y.cost+1⟩

theorem polynomial (F : Constants) (k : ℕ) :
    Bound bits (fun g=>width (prepare F k g.raw).val+(prepare F k g.raw).cost) := by
  let x (g:Graph):=ScheduleFront.run F k g.raw
  let y (g:Graph):=PrepEarly.run g.raw (x g).val.m (x g).val.cap (x g).val.reps
  have front : Bound bits (fun g=>ScheduleFront.units (x g).val+(x g).cost) :=
    by
      obtain ⟨C,d,h⟩:=ScheduleFront.polynomial F k
      exact of_power ⟨C,d,fun g=>h g.raw⟩
  obtain ⟨P,hP⟩:=PrepEarly.polynomial
  have idx : Bound bits (fun g=>bits g+(x g).val.m+(x g).val.cap+(x g).val.reps) := by
    apply ((input bits).add front).weaken
    intro g
    dsimp only [ScheduleFront.units]
    omega
  have geo : Bound bits (fun g=>MachineFront.weight (y g).val+(y g).cost) :=
    (idx.applyP P).weaken (fun g=>hP g _ _ _)
  have first : Bound bits (fun g=>RepeatedMachine.weight (early F k g.raw).val+(early F k g.raw).cost) := by
    apply ((front.add geo).add (const bits 1)).weaken
    intro g
    change (MachineFront.weight (y g).val+(x g).val.h)+((x g).cost+(y g).cost+1)≤_
    dsimp only [ScheduleFront.units]
    omega
  have finish:=(RepeatedMachine.polynomial F).after (fun g:Graph=>(early F k g.raw).val)
    (first.weaken (fun _=>Nat.le_add_right _ _))
  apply (((first.add finish).add (const bits 1)).add (const bits (2*width Preprocessing.emptyPacket+1))).weaken
  intro g
  unfold prepare
  split <;> dsimp only <;> omega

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

theorem agrees (F : Constants) (k : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (V : Valid F ν μ) (g : Graph) :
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

end MostLikelyDelaunay.RepeatedConstruction
