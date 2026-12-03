-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.MarkAxis
import MostLikelyDelaunay.SiteFractions
import MostLikelyDelaunay.GenericPlacement

namespace MostLikelyDelaunay.CellCandidates
open LayoutCode LayoutLists LayoutFrameTools SiteFractions
open WordMachine Fold CompileUnary

def mulU : Op (ℕ×ℕ) ℕ where
  val x:=x.1*x.2
  tm:=call (side true) (side false) productMachine
  run x:=by
    rw [invoke]
    change (execute _ (execute (side true) (CompilePair.pairWord _ _) []).val
      (execute (side false) (CompilePair.pairWord _ _) []).val).val=_
    rw [halves,halves];exact product_exact ..

def width : Op ℕ ℕ := ((((var.pair var).comp mulU).pair var).comp mulU).add (konst 1)

theorem width_ok (n : ℕ) : width.val n=n^3+1 := by change n*n*n+1=n^3+1;ring

abbrev Input := (Frac×(Frac×ℕ))×ℕ

private def fraction (num den : Op Input BinaryOps.N) : Op Input Frac :=
  (num.pair (konst ⟨0⟩)).pair den

def coordinate : Op Input Frac :=
  let i:=((snd.add (konst 1)).comp MarkAxis.binary)
  let k:=((fst.R.R.add (konst 1)).comp MarkAxis.binary)
  addF native fst.L (mulF native fst.R.L (fraction i k))

theorem coord_ok (p d : Frac) (k i : ℕ) (hp : proper p) (hd : proper d) :
    let z:=coordinate.val ((p,d,k),i)
    proper z ∧ val z=InsertionBox.coord (val p) (val d) k i := by
  let x:Input:=((p,d,k),i)
  let f:Op Input Frac:=fraction ((snd.add (konst 1)).comp MarkAxis.binary)
    ((fst.R.R.add (konst 1)).comp MarkAxis.binary)
  have hf:proper (f.val x):=by change k+1 ≠ 0;omega
  change proper ((addF native fst.L (mulF native fst.R.L f)).val x) ∧ _=_
  refine ⟨(add_ok ..).2 ⟨hp,(mul_ok ..).2 ⟨hd,hf⟩⟩,?_⟩
  change val ((addF native fst.L (mulF native fst.R.L f)).val x)=_
  rw [add_val _ _ _ _ hp ((mul_ok ..).2 ⟨hd,hf⟩),mul_val]
  change val p+val d*((((i+1:ℕ):ℚ)-0)/((k+1:ℕ):ℚ))=_
  simp only [InsertionBox.coord,Nat.cast_add,Nat.cast_one,sub_zero,mul_div_assoc]

def axis : Op (Frac×(Frac×ℕ)) (List Frac) :=
  (var.pair (snd.R.comp range)).comp coordinate.mapE

private theorem axis_ok (p d : Frac) (k : ℕ) (hp : proper p) (hd : proper d) :
    let xs:=axis.val (p,d,k)
    (∀ x∈xs,proper x) ∧ xs.map val=(List.range k).map (InsertionBox.coord (val p) (val d) k) := by
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
    exact (coord_ok p d k i hp hd).1
  · change ((List.range k).map (fun i=>coordinate.val ((p,d,k),i))).map val=_
    rw [List.map_map];exact List.map_congr_left (fun i _=>(coord_ok p d k i hp hd).2)

private def product : Op (List Frac×List Frac) (List XY) :=
  (snd.pair fst).comp (((snd.pair fst).comp ((fst.pair snd).mapE)).flatE)

def candidates : Op (XY×(Frac×ℕ)) (List XY) :=
  (((fst.L.pair snd).comp axis).pair ((fst.R.pair snd).comp axis)).comp product

theorem candidates_ok (p : XY) (d : Frac) (k : ℕ) (hp : good p) (hd : proper d) :
    let xs:=candidates.val (p,d,k)
    (∀ x∈xs,good x) ∧ xs.map xy=InsertionBox.candidates (xy p) (val d) k := by
  let as:=axis.val (p.1,d,k)
  let bs:=axis.val (p.2,d,k)
  change (∀ x∈as.flatMap (fun a=>bs.map (fun b=>(a,b))),good x) ∧ _=_
  have ⟨ha,ea⟩:=axis_ok p.1 d k hp.1 hd
  have ⟨hb,eb⟩:=axis_ok p.2 d k hp.2 hd
  constructor
  · intro x hx;obtain ⟨a,ma,h⟩:=List.mem_flatMap.mp hx
    obtain ⟨b,mb,rfl⟩:=List.mem_map.mp h
    exact ⟨ha a ma,hb b mb⟩
  · change (as.flatMap (fun a=>bs.map (fun b=>(a,b)))).map xy=_
    have lift (a : Frac) :
        (bs.map (fun b=>(a,b))).map xy=(List.range k).map (fun j=>(val a,InsertionBox.coord (val p.2) (val d) k j)) := by
      have h:=congrArg (List.map (Prod.mk (val a))) eb
      simpa only [bs,List.map_map,Function.comp_def,xy] using h
    rw [List.map_flatMap]
    change as.flatMap (fun a=>(bs.map (fun b=>(a,b))).map xy)=_
    simp only [lift]
    have h:=congrArg (List.flatMap (fun x=>(List.range k).map (fun j=>(x,InsertionBox.coord (val p.2) (val d) k j)))) ea
    simpa only [as,xy,InsertionBox.candidates,List.flatMap_map,Function.comp_def] using h

end MostLikelyDelaunay.CellCandidates
