-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.SingleMachine
import MostLikelyDelaunay.SingleGuard

namespace MostLikelyDelaunay.Preprocessing
open SingleMachine GraphShape FaceCost BitArithmeticWords GridEdgeListProducer GridSparseLabels
open SingleSchedule CandidateTemplate Enumerated Probability PolynomialBounds
open scoped DictPrimitives

def emptyPacket : Packet := (List.ofFn RadialCorrectness.empty.centres,[])

def prepare (F : Constants) (raw : List Arc) : Meter Packet :=
  if raw=[] then ⟨emptyPacket,width emptyPacket+1⟩ else
    let x:=MachineFront.run F raw
    let y:=finish F x.val
    ⟨y.val,x.cost+y.cost+1⟩

theorem polynomial (F : Constants) : Bound bits (fun g=>width (prepare F g.raw).val+(prepare F g.raw).cost) := by
  have u:=MachineFront.polynomial F
  have f:=(SingleMachine.polynomial F).after (fun g:Graph=>(MachineFront.run F g.raw).val)
    (u.weaken (fun _=>Nat.le_add_right _ _))
  apply (((u.add f).add (const bits 1)).add (const bits (2*width emptyPacket+1))).weaken
  intro g
  unfold prepare
  split <;> dsimp only <;> omega

attribute [local irreducible] Enumerated.sites Enumerated.table SingleSchedule.bound
  GraphShape.template GridSparseLabels.names
  GeometryMarked.marks DecoderOracle.dictionary GraphShape.run Cells.prepare

theorem canonical {F : Constants} (g : Graph)
    (he : 0<F.exponent) (hc : 0<F.c) (hp : 0<F.tailPower)
    (nonempty : g.raw≠[]) (hn : 0<(sites g.raw (bound F g.raw)).length) (hb : 0<beta F g.raw) :
    (prepare F g.raw).val =
    (List.ofFn (SingleGuard.geometric (template g) F).centres,
      DecoderOracle.dictionary (template g) (List.finRange (table (bound F g.raw)).length)) := by
  let A:=template g
  let b:=bound F g.raw
  let xs:=sites g.raw b
  let r:ℚ:=SingleDictExact.radius (raw:=g.raw) b
  let e : MachineFront.Early:=⟨Suitable.budget g.raw,b,ShapeData.target g.raw A.D,
    ((r,(Enumerated.P g.raw b,S g.raw b)),xs),CounterTable.scales b⟩
  have early : (MachineFront.run F g.raw).val=e := by
    dsimp only [MachineFront.run]
    rw [ParamFront.correct F he hc,GraphShape.evaluated g]
    rw [Cells.evaluated]
    rfl
  have ncell : (cellCount e).val=count A b := CycleHeader.correct A b
  have pi : paramInput e=ParamFinal.dataWith F A (width xs) := by
    rw [paramInput_eq,ncell]
    rfl
  let tau:=tolerance F A
  let s:=index F g.raw
  let sig:=SingleGuard.sigma g.raw b s tau
  have pars : (parameters F e).val=(sig,tau) := by
    unfold parameters
    rw [pi]
    exact ParamFinal.correct_with_B F A (width xs) hp hn hb
  have tab : (tables e).val=(DecoderOracle.dictionary A (List.finRange (table b).length),GeometryMarked.marks A b) := by
    exact DictPrepare.evaluated A b
  simp only [prepare,ite_eq_right nonempty]
  change (finish F (MachineFront.run F g.raw).val).val=_
  rw [early]
  change (GeometryMarkedProgram.program.val (finalInput e (parameters F e).val (tables e).val.2),
    (tables e).val.1)=_
  rw [tab,pars]
  exact Prod.ext (SingleGuard.coordinates A b s tau) rfl

end MostLikelyDelaunay.Preprocessing
