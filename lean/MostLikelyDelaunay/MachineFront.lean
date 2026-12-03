-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.GraphShape
import MostLikelyDelaunay.Cells
import MostLikelyDelaunay.ParamFront
import MostLikelyDelaunay.DictPrepare

namespace MostLikelyDelaunay.MachineFront
open GridEdgeListProducer GridSparseLabelBits BitArithmeticWords FaceCost SingleSchedule GraphShape PolynomialBounds
open scoped CounterTable in
def scaleCost (b : ℕ) := CounterTable.scalesC.cost b

open scoped DictPrimitives

structure Early where
  m : ℕ
  cap : ℕ
  shape : ShapeData.Shape
  geo : Cells.Output
  scales : List (ℚ×ℚ×ℚ)

def weight (e : Early) := e.m+e.cap+width e.shape+width e.geo+width e.scales+1

def run (F : Constants) (raw : List Arc) : Meter Early :=
  let u:=ParamFront.run F raw
  let sh:=GraphShape.run raw
  let b:=u.val.2
  let x:=Cells.prepare raw b
  let scales:=CounterTable.scales b
  let e:Early:=⟨u.val.1,b,sh.val,x.val,scales⟩
  ⟨e,u.cost+sh.cost+x.cost+scaleCost b+weight e+inputBits raw+1⟩

attribute [local irreducible] ParamFront.run GraphShape.run Cells.prepare CounterTable.scales

theorem polynomial (F : Constants) :
    Bound bits (fun g=>weight (run F g.raw).val+(run F g.raw).cost) := by
  let u (g:Graph):=ParamFront.run F g.raw
  let sh (g:Graph):=GraphShape.run g.raw
  let b (g:Graph):=(u g).val.2
  let x (g:Graph):=Cells.prepare g.raw (b g)
  let sc (g:Graph):=CounterTable.scales (b g)
  obtain ⟨c,k,h⟩:=ParamFront.polynomial F
  have hu : Bound bits (fun g=>(u g).val.1+(u g).val.2+(u g).cost) := by
    apply of_power;refine ⟨c,k,fun g=>?_⟩
    have z:=h g.raw
    change (u g).val.1+1+((u g).val.2+1)+1+(u g).cost≤_ at z
    change _≤c*(inputBits g.raw+1)^k
    omega
  have hb : Bound bits b:=hu.weaken (fun g=>by dsimp only [b];omega)
  have hs : Bound bits (fun g=>width (sh g).val+(sh g).cost):=GraphShape.polynomial
  obtain ⟨P,hw⟩:=Cells.certified
  have hx : Bound bits (fun g=>width (x g).val+(x g).cost) := by
    apply (((input bits).add hb).applyP P).weaken
    intro g
    exact (Nat.le_add_right _ _).trans (hw g.raw (b g) g.degree g.simple g.planar)
  obtain ⟨ct,kt,ht⟩:=CounterTable.polynomial
  have ht' : Bound bits (fun g=>width (sc g)+scaleCost (b g)) :=
    (of_power (n:=id) (f:=fun b=>width (CounterTable.scales b)+scaleCost b) ⟨ct,kt,ht⟩).after b hb
  let total:=(((hu.add hs).add hx).add ht').add ((input bits).add (const bits 3))
  apply (total.add total).weaken
  intro g
  change ((u g).val.1+b g+width (sh g).val+width (x g).val+width (sc g)+1)+
    ((u g).cost+(sh g).cost+(x g).cost+scaleCost (b g)+
    ((u g).val.1+b g+width (sh g).val+width (x g).val+width (sc g)+1)+bits g+1)≤_
  dsimp only [b]
  omega

end MostLikelyDelaunay.MachineFront
