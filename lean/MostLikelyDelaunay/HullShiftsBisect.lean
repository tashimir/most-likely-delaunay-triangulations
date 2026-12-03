-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachineTune
import MostLikelyDelaunay.HullTargets
import MostLikelyDelaunay.QuantilePhi

namespace MostLikelyDelaunay.HullShiftsBisect
open LayoutCode RationalMachine SamplerLoop BinaryOps FaceCost
open HullEdgePolynomial
open HullMachineTune (pointOp pointOp_val tuneOp tuneOp_val)
open CellCandidates (mulU)

attribute [local irreducible] pointOp tuneOp

abbrev BS (γ : Type) := γ×ℚ×ℚ×ℕ×N

abbrev BI (γ : Type) := γ×ℚ×ℚ×ℕ

private def twice : Op N N := (var.pair var).comp plus
private def twiceOne : Op N N := (twice.pair (konst (N.mk 1))).comp plus

variable {γ : Type} [Rep γ]

def bstep (oracle : Op (γ×ℚ) ℚ) : Op (BS γ) (BS γ) :=
  let g : Op (BS γ) γ:=fst
  let target : Op (BS γ) ℚ:=snd.L
  let S : Op (BS γ) ℚ:=snd.R.L
  let r : Op (BS γ) ℕ:=snd.R.R.L
  let j : Op (BS γ) N:=snd.R.R.R
  let mid:=(S.pair ((j.comp twiceOne).pair (r.add (konst 1)))).comp pointOp
  let value:=(g.pair mid).comp oracle
  let next:=BinaryOps.branch (leQ value target) (j.comp twiceOne) (j.comp twice)
  g.pair (target.pair (S.pair ((r.add (konst 1)).pair next)))

theorem bstep_val (oracle : Op (γ×ℚ) ℚ) (g : γ) (target S : ℚ) (r : ℕ) (j : N) :
    (bstep oracle).val (g,target,S,r,j)=
      (g,target,S,r+1,
        if oracle.val (g,HullBisection.point S (2*j.n+1) (r+1))≤target
        then N.mk (2*j.n+1) else N.mk (2*j.n)) := by
  change (g,target,S,r+1,
    if decide (oracle.val (g,pointOp.val (S,N.mk (j.n+j.n+1),r+1))≤target)
    then N.mk (j.n+j.n+1) else N.mk (j.n+j.n))=_
  rw [pointOp_val]
  simp only [decide_eq_true_eq,show j.n+j.n=2*j.n by ring]

private def binit : Op (BI γ) (BS γ) :=
  fst.pair (snd.L.pair (snd.R.L.pair ((konst 0).pair (konst (N.mk 0)))))

def bstate (oracle : Op (γ×ℚ) ℚ) (x : BI γ) (r : ℕ) : BS γ :=
  (x.1,x.2.1,x.2.2.1,r,
    N.mk (HullBisection.index (fun s=>oracle.val (x.1,s)) x.2.1 x.2.2.1 r))

theorem iterate_bstate (oracle : Op (γ×ℚ) ℚ) (x : BI γ) (r : ℕ) :
    (bstep oracle).val^[r] (binit.val x)=bstate oracle x r := by
  induction r with
  | zero=>rfl
  | succ r ih=>
    rw [Function.iterate_succ_apply',ih]
    unfold bstate
    rw [bstep_val]
    simp only [HullBisection.index]
    split_ifs <;> rfl

private def bW : P := .times (.k 3) (.plus .var (.k 2))

theorem bstate_room (oracle : Op (γ×ℚ) ℚ) (x : BI γ) (r : ℕ) (hr : r≤x.2.2.2) :
    (enc (bstate oracle x r)).length≤bW.atN ((enc (binit.val x)).length+x.2.2.2) := by
  have lt:=HullBisection.index_lt (fun s=>oracle.val (x.1,s)) x.2.1 x.2.2.1 r
  have bits : (enc (N.mk (HullBisection.index (fun s=>oracle.val (x.1,s))
      x.2.1 x.2.2.1 r))).length≤r := by
    change (Nat.bits _).length ≤ r
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr lt
  have z : (enc (N.mk 0)).length=0 := rfl
  change (enc (x.1,x.2.1,x.2.2.1,r,N.mk (HullBisection.index (fun s=>oracle.val (x.1,s))
      x.2.1 x.2.2.1 r))).length≤
    3*((enc (x.1,x.2.1,x.2.2.1,(0:ℕ),N.mk 0)).length+x.2.2.2+2)
  simp only [len_pair,len_nat,z] at *
  omega

private def bRun (oracle : Op (γ×ℚ) ℚ) : Op (BI γ) (BS γ) :=
  loop binit snd.R.R (bstep oracle) (fun x r=>(bstep oracle).val^[r] (binit.val x)) bW (fun _=>rfl)
    (fun _ _ _=>(Function.iterate_succ_apply' ..).symm)
    (fun x r h=>by
      rw [iterate_bstate]
      exact bstate_room oracle x r h)

def bisectOp (oracle : Op (γ×ℚ) ℚ) : Op (BI γ) ℚ :=
  let fin:=bRun oracle
  ((fin.R.R.L).pair ((fin.R.R.R.R.comp twiceOne).pair (fin.R.R.R.L.add (konst 1)))).comp pointOp

theorem bisectOp_val (oracle : Op (γ×ℚ) ℚ) (g : γ) (target S : ℚ) (k : ℕ) :
    (bisectOp oracle).val (g,target,S,k)=
      HullBisection.scale (fun x=>oracle.val (g,x)) target S k := by
  let x : BI γ:=(g,target,S,k)
  change pointOp.val (((bstep oracle).val^[k] (binit.val x)).2.2.1,
    N.mk (((bstep oracle).val^[k] (binit.val x)).2.2.2.2.n+
      ((bstep oracle).val^[k] (binit.val x)).2.2.2.2.n+1),
    ((bstep oracle).val^[k] (binit.val x)).2.2.2.1+1)=_
  rw [iterate_bstate,pointOp_val]
  simp only [x,bstate,HullBisection.scale]
  congr 1
  ring

attribute [local irreducible] bisectOp

def shiftCdf : Op (ℕ×ℚ) ℚ :=
  ((fst.add (konst 7)).pair (sub snd (konst (1/4)))).comp HullMachinePhi.evalB

theorem shiftCdf_val (q : ℕ) (x : ℚ) :
    shiftCdf.val (q,x)=HullTargetsShift.shiftedCdf q x := by
  rw [HullTargetsShift.shiftedCdf,HullMachinePhi.evaluator_pow]
  rfl

def shiftOp : Op (ℚ×ℕ) ℚ :=
  sub ((snd.pair (fst.pair ((konst (1/2)).pair snd))).comp (bisectOp shiftCdf)) (konst (1/4))

theorem shiftOp_val (p : ℚ) (q : ℕ) : shiftOp.val (p,q)=HullTargetsShift.shiftQ p q := by
  change (bisectOp shiftCdf).val (q,p,1/2,q)-1/4=_
  have e : (fun x=>shiftCdf.val (q,x))=HullTargetsShift.shiftedCdf q :=
    funext (shiftCdf_val q)
  rw [bisectOp_val,HullTargetsShift.shiftQ,e]

def sizeU : Op ℕ ℕ := MarkAxis.binary.comp QuantilePhi.sizeN

theorem sizeU_val (n : ℕ) : sizeU.val n=n.size := rfl

abbrev Par := ℕ×ℕ×N

def kOp : Op Par ℕ :=
  let U : Op Par ℕ:=fst
  let m : Op Par ℕ:=snd.L
  let sA : Op Par ℕ:=snd.R.comp QuantilePhi.sizeN
  let work:=((((U.pair U).comp mulU).add m).add sA).add (konst 32)
  (work.pair (konst 16)).comp mulU

theorem kOp_val (U m : ℕ) (A : N) : kOp.val (U,m,A)=HullScaleBudget.k U m A.n := by
  change (U*U+m+A.n.size+32)*16=16*(U^2+m+A.n.size+32)
  ring

attribute [local irreducible] kOp sizeU

def precOp : Op Par ℕ :=
  let m : Op Par ℕ:=snd.L
  let s:=((m.add m).add (konst 4)).comp sizeU
  (((m.add (kOp.add kOp)).add (konst 16)).add (s.add s))

theorem precOp_val (U m : ℕ) (A : N) :
    precOp.val (U,m,A)=HullItemScale.precision U m A.n := by
  change m+(kOp.val (U,m,A)+kOp.val (U,m,A))+16+(sizeU.val (m+m+4)+sizeU.val (m+m+4))=_
  rw [kOp_val,sizeU_val,HullItemScale.precision]
  rw [show m+m+4=2*m+4 by ring]
  ring

def limitOp : Op Par ℚ :=
  divQ (konst 1) (mul (mul (konst 1600) (fst.comp rational)) (kOp.comp rational))

theorem limitOp_val (U m : ℕ) (A : N) :
    limitOp.val (U,m,A)=HullScaleBudget.limit U m A.n := by
  change 1/(1600*(U:ℚ)*(kOp.val (U,m,A):ℚ))=_
  rw [kOp_val]
  rfl

def targetOp : Op (Par×N) ℚ :=
  divQ (snd.comp HullMachineCap.natQ)
    (((fst.comp kOp).comp BinarySearch.power).comp HullMachineCap.natQ)

theorem targetOp_val (U m : ℕ) (A a : N) :
    targetOp.val ((U,m,A),a)=HullScaleBudget.target U m A.n a.n := by
  change (a.n:ℚ)/((2^(kOp.val (U,m,A)):ℕ):ℚ)=_
  rw [kOp_val,HullScaleBudget.target,Nat.cast_pow,Nat.cast_ofNat]

attribute [local irreducible] precOp limitOp targetOp

abbrev IS := Edge×ℕ×ℕ×ℕ×N×N

def itemScaleOp : Op IS ℚ :=
  let e : Op IS Edge:=fst
  let n : Op IS ℕ:=snd.L
  let par : Op IS Par:=snd.R.L.pair (snd.R.R.L.pair snd.R.R.R.L)
  let a : Op IS N:=snd.R.R.R.R
  let q:=par.comp precOp
  let U : Op IS ℕ:=snd.R.L
  (e.pair (n.pair (U.pair ((q.add (konst 1)).pair (((par.pair a).comp targetOp).pair
    ((par.comp limitOp).pair (q.add (U.comp sizeU)))))))).comp tuneOp

theorem itemScaleOp_val (e : Edge) (n U m : ℕ) (A a : N) :
    itemScaleOp.val (e,n,U,m,A,a)=HullItemScale.result e n U m A.n a.n := by
  change tuneOp.val (e,n,U,precOp.val (U,m,A)+1,targetOp.val ((U,m,A),a),limitOp.val (U,m,A),
    precOp.val (U,m,A)+sizeU.val U)=_
  rw [precOp_val,targetOp_val,limitOp_val,sizeU_val,tuneOp_val]
  rfl

end MostLikelyDelaunay.HullShiftsBisect
