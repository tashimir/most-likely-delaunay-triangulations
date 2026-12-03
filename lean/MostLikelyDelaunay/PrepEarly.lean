-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.PrepCosts
import MostLikelyDelaunay.GeomTemplate

namespace MostLikelyDelaunay.PrepEarly
open GridEdgeListProducer GridSparseLabelBits BitArithmeticWords FaceCost GraphShape PolynomialBounds
open PrepCosts PrepRows GeomTable MachineFront
open scoped DictPrimitives

def keyCost (b r : ℕ) := 100*((b+r+1)*(b+r+1))*((b+r+1)*(b+r+1))

def run (raw : List Arc) (m b r : ℕ) : Meter Early :=
  let sh:=GraphShape.run raw
  let pars:=repeatRows (CounterTable.scales b) r
  let rows:=batch raw b r
  let joint:=Cells.joint
  let e : Early:=⟨m,key b r,sh.val,joint.val rows.val,pars.val⟩
  ⟨e,sh.cost+scaleCost b+pars.cost+rows.cost+joint.cost rows.val+keyCost b r+weight e+inputBits raw+1⟩

theorem evaluated (g : Graph) (m b r : ℕ) :
    (run g.raw m b r).val=⟨m,key b r,ShapeData.target g.raw (template g).D,
       (((Separate.radius (p g.raw (key b r)) (c g.raw (key b r)):ℚ),
         (GeomTable.P g.raw (key b r),S g.raw (key b r))),sites g.raw (key b r)),
       scales (key b r)⟩ := by
  unfold run
  simp only [GraphShape.evaluated,batch_exact,Cells.joint_value,repeated,scales_key]
  rfl

attribute [local irreducible] GraphShape.run Cells.joint batch CounterTable.scales repeatRows key

theorem bound :
    Bound size (fun x=>weight (run x.g.raw x.m x.b x.r).val+(run x.g.raw x.m x.b x.r).cost) := by
  let sh (x:Args):=GraphShape.run x.g.raw
  let sc (x:Args):=CounterTable.scales x.b
  let ps (x:Args):=repeatRows (sc x) x.r
  let rs (x:Args):=batch x.g.raw x.b x.r
  let joint:=Cells.joint
  have bs : Bound size (fun x=>width (sh x).val+(sh x).cost) := GraphShape.polynomial.after Args.g hBits
  obtain ⟨c,k,h⟩:=CounterTable.polynomial
  have bc : Bound size (fun x=>width (sc x)+scaleCost x.b) :=
    (of_power (n:=id) (f:=fun b=>width (CounterTable.scales b)+scaleCost b) ⟨c,k,h⟩).after Args.b hb
  have bp : Bound size (fun x=>width (ps x).val+(ps x).cost) :=
    repPoly sc Args.r (bc.weaken (fun _=>Nat.le_add_right ..)) hr
  have br : Bound size (fun x=>width (rs x).val+(rs x).cost) := batch_poly
  have bj : Bound size (fun x=>width (joint.val (rs x).val)+joint.cost (rs x).val) :=
    ((br.weaken (g:=fun x=>width (rs x).val) (fun _=>Nat.le_add_right ..)).applyP joint.cap).weaken
      (fun x=>joint.valid (rs x).val)
  have t:= (hb.add hr).add (const size 1)
  have u:= t.mul t
  have bk : Bound size (fun x=>key x.b x.r):=
    u.weaken (fun x=>by simpa only [pow_two] using key_bound x.b x.r)
  have bkCost : Bound size (fun x=>keyCost x.b x.r):=((const size 100).mul u).mul u
  let a:=(((hm.add bk).add bs).add bc).add bp
  let v:=((br.add bj).add bkCost).add hBits
  let everything:=(a.add v).add (const size 2)
  apply (everything.add everything).weaken
  intro x
  change (x.m+key x.b x.r+width (sh x).val+width (joint.val (rs x).val)+width (ps x).val+1)+
    ((sh x).cost+scaleCost x.b+(ps x).cost+(rs x).cost+joint.cost (rs x).val+keyCost x.b x.r+
    (x.m+key x.b x.r+width (sh x).val+width (joint.val (rs x).val)+width (ps x).val+1)+bits x.g+1)≤_
  omega

theorem polynomial : ∃ H : FaceCost.P,∀ (g:Graph) (m b r : ℕ),
    weight (run g.raw m b r).val+(run g.raw m b r).cost≤H.atN (bits g+m+b+r) := by
  obtain ⟨H,h⟩:=bound
  exact ⟨H,fun g m b r=>h ⟨g,m,b,r⟩⟩

end MostLikelyDelaunay.PrepEarly
