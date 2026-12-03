-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.AmpFinish
import MostLikelyDelaunay.CellJitterAll

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace MostLikelyDelaunay.AmpAllFinish
open LayoutCode SiteFractions SiteFields SingleSchedule GeomTable GraphShape
open scoped ParamArithmetic

def move : Op LastSites.Input (List XY) :=
  let shifted:=((fst.L.pair snd.L).pair snd.R).comp machineCode
  (shifted.pair fst).comp CellJitterAll.sites

def fromData (F : Constants) : Op AmpFinish.Input (List XY) :=
  let i:=(fst.pair (snd.L.pair snd.R.L)).comp AmpFinish.numbers
  ((i.comp (AmpFinish.precision F)).pair (snd.R.R.pair snd.R.L)).comp move

attribute [local irreducible] CellJitterAll.sites SiteFields.machineCode GeometryFieldCost.code
  StabilityJitterBits.code GenericCentres.centres GeomTable.sites GeomTable.table
  Marked.marks GraphShape.template GridSparseLabels.names DictOracle.dictionary

private theorem acts (σ τ : Frac) (ms : List RawMark) (xs : List XY)
    (hs : proper σ) (ht : proper τ) (sp : 0<val σ)
    (hm : ∀ m∈ms,validMark m) (hx : ∀ x∈xs,good x) :
    let ys:=move.val ((σ,τ),ms,xs)
    (∀ y∈ys,good y) ∧ ys.map xy=GeometryMarkedProgram.program.val ((xs.map xy,ms.map mark,val σ),val τ) := by
  obtain ⟨e,g⟩:=values σ ms xs hs hm hx
  obtain ⟨a,b⟩:=CellJitterAll.computed (machineCode.val ((σ,ms),xs)) σ τ g hs ht sp
  change (∀ p∈CellJitterAll.sites.val (machineCode.val ((σ,ms),xs),σ,τ),good p) ∧ _
  refine ⟨a,b.trans ?_⟩
  change GenericCentres.centres (val σ) (val τ) ((machineCode.val ((σ,ms),xs)).map xy)=
    StabilityJitterBits.code.val (GeometryFieldCost.code.val (xs.map xy,ms.map mark,val σ),val σ,val τ)
  rw [e]; exact (StabilityJitterBits.value ..).symm

open scoped DictPrimitives in
private theorem cells {raw : List GridEdgeListProducer.Arc} (A : GeomTemplate.Template raw) (b : ℕ) :
    (CycleHeader.fromList (ShapeData.target raw A.D) (scales b)).val=GeomSize.count A b := by
  rw [GeomSize.exact_count]
  change (scales b).length*((CycleHeader.rows _).val+(LayoutBitBound.bridges A.D).length)=_
  rw [scales,List.length_map]
  congr 1
  rw [CycleHeader.rows_exact]
  simp [ShapeData.target,Probability.walk,VisibilityOutline.centres,BarOutline.allCentres,
    LayoutBitBound.bridges,List.length_flatMap,List.map_ofFn,Function.comp_def]

private theorem positive (F : Constants) (i : ScheduleParams.Input) :
    0<(ScheduleParams.sig F).val i := by
  change 0<(ParamBinary.rationalPower (1/2)).val _
  rw [ParamBinary.rationalPower_val]
  exact pow_pos (by norm_num) _

abbrev header (F : Constants) (k : ℕ) (g : Graph) := (ScheduleFront.run F k g.raw).val
abbrev geomKey (F : Constants) (k : ℕ) (g : Graph) :=key (header F k g).cap (header F k g).reps

theorem canonical (F : Constants) (k : ℕ) (g : Graph) (nonempty : g.raw≠[])
    (cs xs : List XY) (ms : List RawMark) (cEq : cs.map xy=S g.raw (geomKey F k g))
    (xEq : xs.map xy=sites g.raw (geomKey F k g)) (mEq : ms.map mark=Marked.marks (template g) (geomKey F k g))
    (hm : ∀ t∈ms,validMark t) (hx : ∀ x∈xs,good x) :
    let ys:=(fromData F).val (AmpFront.fields (header F k g),cs,xs,ms)
    (∀ y∈ys,good y) ∧ ys.map xy=(RepeatedConstruction.prepare F k g.raw).val.1 := by
  let u:=header F k g
  let A:=template g
  let code:=geomKey F k g
  let shape:=ShapeData.target g.raw A.D
  let sites':=sites g.raw code
  let rad:ℚ:=RepeatedDictExact.radius (raw:=g.raw) code
  let e₀ : MachineFront.Early:=⟨u.m,code,shape,((rad,(GeomTable.P g.raw code,S g.raw code)),sites'),scales code⟩
  let e : RepeatedMachine.Early:=⟨e₀,u.h⟩
  have ev : (RepeatedConstruction.early F k g.raw).val=e := by
    change RepeatedMachine.Early.mk (PrepEarly.run g.raw u.m u.cap u.reps).val u.h=e
    rw [PrepEarly.evaluated g]
    rfl
  let i:=AmpFinish.numbers.val (AmpFront.fields u,cs,xs)
  have hM:=congrArg List.length cEq
  have hn:=congrArg List.length xEq
  rw [List.length_map,AmpFinish.centres A] at hM
  rw [List.length_map] at hn
  have eq : i=RepeatedMachine.paramInput e := by
    rw [RepeatedMachine.paramInput_eq]
    change (u.m,cs.length,xs.length,SiteWidth.listWidth.val xs,AmpFront.code.val (u.cap,u.reps),u.h)=
      (u.m,(CycleHeader.fromList shape (scales code)).val,sites'.length,FaceCost.width sites',code,u.h)
    rw [hM,hn,SiteWidth.measured xs hx,xEq,AmpFront.encodes,cells A]
    rfl
  have tt : (RepeatedMachine.tables e).val=(DictOracle.dictionary A (List.finRange (table code).length),
      Marked.marks A code):=PrepDict.evaluated A code
  let p:=(AmpFinish.precision F).val i
  have a:=SiteRead.reads ((ScheduleParams.sig F).val i)
  have b:=SiteRead.reads ((ScheduleParams.tau F).val i)
  have sv:val p.1=(RepeatedMachine.parameters F e).val.1:=a.2.trans (congrArg (ScheduleParams.sig F).val eq)
  have tv:val p.2=(RepeatedMachine.parameters F e).val.2:=b.2.trans (congrArg (ScheduleParams.tau F).val eq)
  obtain ⟨valid,value⟩:=acts p.1 p.2 ms xs a.1 b.1 (a.2.symm ▸ positive F i) hm hx
  refine ⟨valid,value.trans ?_⟩
  rw [xEq,mEq,sv,tv]
  simp only [RepeatedConstruction.prepare,ite_eq_right nonempty]
  rw [ev]
  change _=GeometryMarkedProgram.program.val
    (RepeatedMachine.finalInput e (RepeatedMachine.parameters F e).val (RepeatedMachine.tables e).val.2)
  rw [tt]
  rfl

end MostLikelyDelaunay.AmpAllFinish
