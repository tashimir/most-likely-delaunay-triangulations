-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullSpec
import MostLikelyDelaunay.HullMachineCap
import MostLikelyDelaunay.SamplerEvaluator
import MostLikelyDelaunay.QuantilePhi
import MostLikelyDelaunay.LayoutFrameTools

namespace MostLikelyDelaunay.HullPrepareGeometry
open LayoutCode RationalMachine SamplerLoop BinaryOps FaceCost
open HullEdgePolynomial HullSpec
open HullMachineExpr (mkEdge dxOp dyOp)
open HullMachineCap (natQ rootOp rootOp_val)
open HullMachineFold (foldOp powQ pack_cons)
open CellCandidates (mulU)

variable {α β : Type} [Rep α] [Rep β]

def ofEq (o : Op α β) (f : α → β) (h : ∀ x,o.val x=f x) : Op α β :=
  ⟨f,o.tm,fun x=>(o.run x).trans (congrArg enc (h x))⟩

def cmul (c : ℕ) (x : Op α ℕ) : Op α ℕ := ((konst c).pair x).comp mulU

def sqU (x : Op α ℕ) : Op α ℕ := (x.pair x).comp mulU

def ratU : Op ℕ ℚ := ofEq rational (fun n=>(n:ℚ)) (fun _=>rfl)

def twoPowQ : Op ℕ ℚ := ofEq (BinarySearch.power.comp natQ) (fun n=>(2:ℚ)^n)
  (fun n=>by change ((2^n:ℕ):ℚ)=_; norm_num)

omit [Rep α] in

theorem headD_drop (xs : List α) (i : ℕ) (d : α) : (xs.drop i).headD d=xs.getD i d := by
  induction xs generalizing i with
  | nil=>simp
  | cons x xs _=>cases i <;> simp

def getOp (d : α) : Op (ℕ×List α) α :=
  ofEq (LayoutLists.nthD d) (fun x=>x.2.getD x.1 d) (fun x=>headD_drop x.2 x.1 d)

theorem size_add (x y : ℕ) : (x+y).size≤x.size+y.size+1 := by
  rw [Nat.size_le]
  have hx:=Nat.lt_size_self x
  have hy:=Nat.lt_size_self y
  have a1 : 2^x.size≤2^(x.size+y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 2^y.size≤2^(x.size+y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem len_N (x : N) : (enc x).length=x.n.size := Nat.size_eq_bits_len x.n

theorem fold_plus (xs : List N) (v : N) :
    xs.foldl (fun a b=>plus.val (a,b)) v=N.mk (v.n+(xs.map N.n).sum) := by
  induction xs generalizing v with
  | nil=>show v=N.mk (v.n+0); rfl
  | cons x xs ih=>
    rw [List.foldl_cons,ih]
    show N.mk (v.n+x.n+(xs.map N.n).sum)=N.mk (v.n+(x.n+(xs.map N.n).sum))
    rw [Nat.add_assoc]

theorem sum_size (pre : List N) (v : ℕ) :
    (v+(pre.map N.n).sum).size≤v.size+(enc pre).length := by
  induction pre generalizing v with
  | nil=>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero]
    exact Nat.le_add_right _ _
  | cons x xs ih=>
    have h1:=ih (v+x.n)
    have h2:=size_add v x.n
    have h3 : (enc (x::xs)).length=2*(enc x).length+1+(enc xs).length := pack_cons x xs
    rw [len_N] at h3
    rw [List.map_cons,List.sum_cons,← Nat.add_assoc]
    omega

private def sumW : P := .times (.k 2) .var

private theorem sum_small (v : N) (pre rest : List N) :
    (enc (pre.foldl (fun a b=>plus.val (a,b)) v,rest)).length ≤
      sumW.atN ((enc (v,pre++rest)).length+(pre++rest).length) := by
  rw [fold_plus]
  have hb:=sum_size pre v.n
  have e1:=len_pair (N.mk (v.n+(pre.map N.n).sum)) rest
  have e2:=len_pair v (pre++rest)
  have e3:=HullMachineFold.list_len pre rest
  rw [len_N] at e1 e2
  dsimp only at e1
  simp only [sumW,P.atN]
  omega

def sumN : Op (List N) N :=
  ofEq (((konst (N.mk 0)).pair var).comp (foldOp plus sumW sum_small))
    (fun xs=>N.mk (xs.map N.n).sum)
    (fun xs=>(fold_plus xs (N.mk 0)).trans (congrArg N.mk (Nat.zero_add _)))

abbrev Par := ℕ×ℕ×N

def uOp : Op ℕ ℕ := ofEq (cmul 100 (sqU (var.add (konst 1)))) (fun m=>100*(m+1)^2)
  (fun m=>by change 100*((m+1)*(m+1))=_; ring)

def kOp : Op Par ℕ :=
  ofEq (cmul 16 ((((sqU fst).add snd.L).add (snd.R.comp QuantilePhi.sizeN)).add (konst 32)))
    (fun p=>HullScaleBudget.k p.1 p.2.1 p.2.2.n)
    (fun p=>by
      change 16*(p.1*p.1+p.2.1+p.2.2.n.size+32)=_
      unfold HullScaleBudget.k HullScaleBudget.work
      ring)

def precOp : Op Par ℕ :=
  ofEq (((snd.L.add (cmul 2 kOp)).add (konst 16)).add
      (cmul 2 (((cmul 2 snd.L).add (konst 4)).comp SamplerEvaluator.sizeU)))
    (fun p=>HullItemScale.precision p.1 p.2.1 p.2.2.n) (fun _=>rfl)

def lambdaOp : Op Par ℚ :=
  ofEq (divQ (konst 1) (kOp.comp twoPowQ))
    (fun p=>1/2^(HullScaleBudget.k p.1 p.2.1 p.2.2.n)) (fun _=>rfl)

def betaOp : Op Par ℚ :=
  let n : Op Par ℚ:=((cmul 2 snd.L).add (konst 4)).comp ratU
  let tk2 : Op Par ℚ:=((kOp.comp twoPowQ).pair (konst 2)).comp powQ
  ofEq (divQ (konst 1) (mul (mul (mul (snd.L.comp twoPowQ) tk2) (konst ((2:ℚ)^16)))
      ((n.pair (konst 2)).comp powQ)))
    (fun p=>betaQ p.1 p.2.1 p.2.2.n) (fun _=>rfl)

private def usOp : Op Par ℕ := fst.comp SamplerEvaluator.sizeU

def bitsOp : Op Par ℕ := ofEq (((konst 11).add usOp).add (kOp.comp SamplerEvaluator.sizeU))
  (fun p=>HullItemScale.bits p.1 p.2.1 p.2.2.n) (fun _=>rfl)

private def jOp : Op Par ℕ :=
  ofEq (precOp.add usOp) (fun p=>HullItemScale.precision p.1 p.2.1 p.2.2.n+p.1.size) (fun _=>rfl)

def scaleBitsOp : Op Par ℕ := ofEq ((bitsOp.add (jOp.add (konst 1))).add (jOp.add (konst 1)))
  (fun p=>scaleBits p.1 p.2.1 p.2.2.n) (fun _=>rfl)

def jitterOp : Op (ℕ×ℕ×ℕ×ℕ) ℚ :=
  let V : Op (ℕ×ℕ×ℕ×ℕ) ℕ:=fst
  let s : Op (ℕ×ℕ×ℕ×ℕ) ℕ:=snd.L
  let h : Op (ℕ×ℕ×ℕ×ℕ) ℕ:=snd.R.L
  let n : Op (ℕ×ℕ×ℕ×ℕ) ℕ:=snd.R.R
  let bb:=(h.add (konst 7)).add (cmul 3 n)
  let tb:=(bb.add n).add (konst 1)
  let rad:=(V.add tb).add (konst 2)
  let ex:=(((konst 5).add (cmul 2 s)).add (cmul 2 bb)).add (cmul 2 rad)
  ofEq (divQ (konst 1) (ex.comp twoPowQ))
    (fun x=>HullJitterBits.jitter x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _=>rfl)

def lowerOp : Op (ℕ×ℕ) (ℚ×ℚ) :=
  let jq : Op (ℕ×ℕ) ℚ:=snd.comp ratU
  let mq : Op (ℕ×ℕ) ℚ:=fst.comp ratU
  ofEq ((mul (konst 20) jq).pair (mul (mul (konst 20) jq) (sub jq mq)))
    (fun x=>lowerQ x.1 x.2) (fun _=>rfl)

private def sqQ : Op ℕ ℚ := (ratU.pair (konst 2)).comp powQ

def upperLeftOp : Op ℕ (ℚ×ℚ) :=
  ofEq ((konst 0).pair (mul (konst 20) sqQ)) upperLeftQ (fun _=>rfl)

def upperRightOp : Op ℕ (ℚ×ℚ) :=
  ofEq ((mul (konst 20) ratU).pair (mul (konst 20) sqQ)) upperRightQ (fun _=>rfl)

def probeCentreOp : Op ℕ (ℚ×ℚ) :=
  ofEq ((mul (konst 10) ratU).pair (mul (konst 10) sqQ)) probeCentreQ (fun _=>rfl)

def middleOp : Op (ℕ×ℕ) (ℚ×ℚ) :=
  let l1:=(fst.pair (snd.add (konst 1))).comp lowerOp
  ofEq ((add (divQ lowerOp.L (konst 2)) (divQ l1.L (konst 2))).pair
      (add (divQ lowerOp.R (konst 2)) (divQ l1.R (konst 2))))
    (fun x=>middleQ x.1 x.2) (fun _=>rfl)

def edgeOp : Op (ℕ×ℕ×ℚ) Edge :=
  let mi : Op (ℕ×ℕ×ℚ) (ℕ×ℕ):=fst.pair snd.L
  let md:=mi.comp middleOp
  let pc:=fst.comp probeCentreOp
  let l0:=mi.comp lowerOp
  let l1:=(fst.pair (snd.L.add (konst 1))).comp lowerOp
  ofEq (((sub md.L pc.L).pair ((sub md.R pc.R).pair ((sub l1.L l0.L).pair ((sub l1.R l0.R).pair
      (snd.R.pair (konst 0)))))).comp mkEdge)
    (fun x=>edgeQ x.1 x.2.1 x.2.2) (fun _=>rfl)

theorem natAbs_split (t m : ℕ) : ((t:ℤ)-m).natAbs=(t-m)+(m-t) := by
  omega

def edgeSqOp : Op (ℕ×ℕ) ℕ :=
  let t : Op (ℕ×ℕ) ℕ:=(cmul 2 snd).add (konst 1)
  let d:=((t.pair fst).comp LayoutLists.sub).add ((fst.pair t).comp LayoutLists.sub)
  ofEq ((konst 400).add (cmul 400 (sqU d))) (fun x=>edgeSq x.1 x.2)
    (fun x=>by
      change 400+400*(((2*x.2+1-x.1)+(x.1-(2*x.2+1)))*((2*x.2+1-x.1)+(x.1-(2*x.2+1))))=_
      unfold edgeSq
      rw [show ((2*x.2+1:ℤ)-x.1)=(((2*x.2+1:ℕ):ℤ)-x.1) by norm_cast,natAbs_split]
      ring)

def rootQ : Op (ℕ×ℕ) ℚ :=
  ofEq rootOp (fun x=>HullRadicals.rootApprox x.1 x.2) (fun x=>rootOp_val x.1 x.2)

def roundNormalOp : Op (ℕ×ℕ×ℚ×ℕ) (ℚ×ℚ) :=
  let mi : Op (ℕ×ℕ×ℚ×ℕ) (ℕ×ℕ):=fst.pair snd.L
  let n:=mi.comp edgeSqOp
  let r:=divQ ((n.pair snd.R.R).comp rootQ) (n.comp ratU)
  let e0:=(fst.pair (snd.L.pair (konst 0))).comp edgeOp
  let d : Op (ℕ×ℕ×ℚ×ℕ) ℚ:=snd.R.L
  ofEq ((mul (mul d (e0.comp dyOp)) r).pair (neg (mul (mul d (e0.comp dxOp)) r)))
    (fun x=>roundNormal x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _=>rfl)

def centreOp : Op (ℕ×ℕ×ℚ×ℚ×ℕ) (ℚ×ℚ) :=
  let md:=(fst.pair snd.L).comp middleOp
  let rn:=(fst.pair (snd.L.pair (snd.R.L.pair snd.R.R.R))).comp roundNormalOp
  let s : Op (ℕ×ℕ×ℚ×ℚ×ℕ) ℚ:=snd.R.R.L
  ofEq ((add md.L (mul s rn.L)).pair (add md.R (mul s rn.R)))
    (fun x=>candidateCentre x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun _=>rfl)

end MostLikelyDelaunay.HullPrepareGeometry
