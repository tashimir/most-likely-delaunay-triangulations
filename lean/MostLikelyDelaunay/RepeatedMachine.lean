-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.MachineFront
import MostLikelyDelaunay.UnarySiteHeader
import MostLikelyDelaunay.CycleHeader
import MostLikelyDelaunay.ScheduleParams

namespace MostLikelyDelaunay.RepeatedMachine
open FaceCost BitArithmeticWords GridEdgeListProducer SingleSchedule PolynomialBounds
open scoped DictPrimitives

structure Early extends MachineFront.Early where
  h : ℕ

def weight (e : Early) : ℕ := MachineFront.weight e.toEarly + e.h

abbrev Packet := List GridCurves.Point × List DecoderProgram.Block

def cellCount (e : Early) := CycleHeader.fromList e.shape e.scales
def paramInput (e : Early) : ScheduleParams.Input :=
  let s:=UnarySiteHeader.run e.geo.2
  (e.m,(cellCount e).val,s.val.1,s.val.2,e.cap,e.h)

theorem paramInput_eq (e : Early) : paramInput e=(e.m,(cellCount e).val,e.geo.2.length,width e.geo.2,e.cap,e.h) := by
  simp only [paramInput,(UnarySiteHeader.measured e.geo.2).1]
open scoped ParamArithmetic in
def parameters (F : Constants) (e : Early) : Meter (ℚ×ℚ) :=
  let p:=ScheduleParams.process F
  ⟨p.val (paramInput e),p.cost (paramInput e)+(UnarySiteHeader.run e.geo.2).cost⟩
def tables (e : Early) := DictPrepare.run e.shape e.geo.2 e.geo.1.1 e.scales
def finalInput (e : Early) (p : ℚ×ℚ) (marks : List GeometryFieldCost.Mark) :
    GeometryMarkedProgram.Data := ((e.geo.2,marks,p.1),p.2)

def finish (F : Constants) (e : Early) : Meter Packet :=
  let c:=cellCount e
  let u:=parameters F e
  let t:=tables e
  let x:=finalInput e u.val t.val.2
  let alg:=GeometryMarkedProgram.program
  let ans:Packet:=(alg.val x,t.val.1)
  ⟨ans,c.cost+u.cost+t.cost+alg.cost x+width ans+10*(weight e+c.val+1)^2⟩

private theorem components (e : Early) :
    e.m+e.cap+width e.shape+width e.geo.1.1+width e.geo.2+width e.scales+e.h≤weight e := by
  change _≤e.m+e.cap+width e.shape+(width e.geo.1.1+width e.geo.1.2+1+width e.geo.2+1)+width e.scales+1+e.h
  omega

private theorem counts : Bound weight (fun e=>(cellCount e).val+(cellCount e).cost) := by
  let p:FaceCost.P:=.plus CycleHeader.costP (.times (.k 3) (.plus .var (.k 1)))
  refine ⟨p,fun e=>?_⟩
  have h:=components e
  have c:=CycleHeader.list_bound e.shape e.scales
  have a:=CycleHeader.costP.monotone (show width e.shape+width e.scales≤weight e by omega)
  change (CycleHeader.fromList e.shape e.scales).val+(CycleHeader.fromList e.shape e.scales).cost≤
    CycleHeader.costP.atN (weight e)+3*(weight e+1)
  omega

private theorem scalars (F : Constants) : Bound weight (fun e=>width (parameters F e).val+(parameters F e).cost) := by
  obtain ⟨C,d,h⟩:=ScheduleParams.cost F
  let n (e:Early):=e.m+(cellCount e).val+e.geo.2.length+width e.geo.2+e.cap+e.h+12
  have hn : Bound weight n := by
    apply ((((input weight).add (input weight)).add counts).add (const weight 12)).weaken
    intro e
    have:=components e
    have:=length_le_width e.geo.2
    dsimp only [n];omega
  apply (((const weight C).mul (hn.applyP (powP .var d))).add ((const weight 10).mul (((input weight).add (const weight 1)).applyP (powP .var 2)))).weaken
  intro e
  simp only [powP_at,FaceCost.P.atN]
  have j:=UnarySiteHeader.measured e.geo.2
  have jj:=j.2.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (show width e.geo.2+1≤weight e+1 by have:=components e;omega) 2))
  dsimp only [parameters]
  rw [paramInput_eq]
  have hs:=h e.m (cellCount e).val e.geo.2.length (width e.geo.2) e.cap e.h
  dsimp only [n] at *
  omega

private theorem rows : Bound weight (fun e=>width (tables e).val+(tables e).cost) := by
  obtain ⟨C,k,h⟩:=DictPrepare.polynomial
  apply of_power;refine ⟨C,k,fun e=>?_⟩
  exact (h _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show width e.shape+width e.geo.2+width e.geo.1.1+width e.scales+1≤weight e+1 by have:=components e;omega) k))

theorem polynomial (F : Constants) : Bound weight (fun e=>width (finish F e).val+(finish F e).cost) := by
  let p:=GeometryMarkedProgram.program
  let x (e:Early):=finalInput e (parameters F e).val (tables e).val.2
  have hx : Bound weight (fun e=>width (x e)) := by
    apply ((((input weight).add (scalars F)).add rows).add (const weight 3)).weaken
    intro e
    have:=components e
    change (width e.geo.2+(width (tables e).val.2+width (parameters F e).val.1+1)+1)+width (parameters F e).val.2+1≤
      weight e+(width (parameters F e).val.1+width (parameters F e).val.2+1+(parameters F e).cost)+
        (width (tables e).val.1+width (tables e).val.2+1+(tables e).cost)+3
    omega
  have last : Bound weight (fun e=>width (p.val (x e))+p.cost (x e)) :=
    (hx.applyP p.cap).weaken (fun e=>p.valid (x e))
  let scan:=((input weight).add counts).add (const weight 1)
  let total:=(((counts.add (scalars F)).add rows).add last).add (const weight 1)
  apply ((total.add total).add ((const weight 10).mul (scan.applyP (powP .var 2)))).weaken
  intro e
  simp only [powP_at,FaceCost.P.atN]
  change (width (p.val (x e))+width (tables e).val.1+1)+
    ((cellCount e).cost+(parameters F e).cost+(tables e).cost+p.cost (x e)+
     (width (p.val (x e))+width (tables e).val.1+1)+10*(weight e+(cellCount e).val+1)^2)≤_
  have h:=Nat.pow_le_pow_left (show weight e+(cellCount e).val+1≤
      weight e+((cellCount e).val+(cellCount e).cost)+1 by omega) 2
  have a:width (tables e).val=width (tables e).val.1+width (tables e).val.2+1:=rfl
  omega

end MostLikelyDelaunay.RepeatedMachine
