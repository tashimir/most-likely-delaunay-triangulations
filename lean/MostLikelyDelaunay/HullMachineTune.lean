-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachineCap
import MostLikelyDelaunay.HullItemScale

namespace MostLikelyDelaunay.HullMachineTune
open LayoutCode RationalMachine SamplerLoop HullEdgePolynomial
open HullMachineExpr HullMachineCap BinaryOps FaceCost RationalClearanceBits
open CellCandidates (mulU)

abbrev BS := Edge×ℕ×ℕ×ℕ×ℚ×ℚ×ℕ×N

abbrev BI := Edge×ℕ×ℕ×ℕ×ℚ×ℚ×ℕ

def withScale : Op (Edge×ℚ) Edge :=
  (fst.comp axOp).pair ((fst.comp ayOp).pair ((fst.comp dxOp).pair ((fst.comp dyOp).pair
    ((fst.comp shiftOp).pair snd)))) |>.comp mkEdge

theorem withScale_val (e : Edge) (s : ℚ) : withScale.val (e,s)={e with scale:=s} := rfl

def pointOp : Op (ℚ×N×ℕ) ℚ :=
  divQ (mul fst (snd.L.comp natQ)) ((snd.R.comp BinarySearch.power).comp natQ)

theorem pointOp_val (S : ℚ) (j : N) (k : ℕ) : pointOp.val (S,j,k)=HullBisection.point S j.n k := by
  change S*(j.n:ℚ)/((2^k:ℕ):ℚ)=_
  unfold HullBisection.point
  push_cast
  rfl

attribute [local irreducible] capOp pointOp

private def twice : Op N N := (var.pair var).comp plus
private def twiceOne : Op N N := (twice.pair (konst (N.mk 1))).comp plus

def step : Op BS BS :=
  let e : Op BS Edge:=fst
  let n : Op BS ℕ:=snd.L
  let U : Op BS ℕ:=snd.R.L
  let q : Op BS ℕ:=snd.R.R.L
  let target : Op BS ℚ:=snd.R.R.R.L
  let S : Op BS ℚ:=snd.R.R.R.R.L
  let r : Op BS ℕ:=snd.R.R.R.R.R.L
  let j : Op BS N:=snd.R.R.R.R.R.R
  let mid:=(S.pair ((j.comp twiceOne).pair (r.add (konst 1)))).comp pointOp
  let value:=((e.pair mid).comp withScale).pair (n.pair (U.pair q)) |>.comp capOp
  let next:=BinaryOps.branch (leQ value target) (j.comp twiceOne) (j.comp twice)
  e.pair (n.pair (U.pair (q.pair (target.pair (S.pair ((r.add (konst 1)).pair next))))))

theorem step_val (e : Edge) (n U q : ℕ) (target S : ℚ) (r : ℕ) (j : N) :
    step.val (e,n,U,q,target,S,r,j)=
      (e,n,U,q,target,S,r+1,
        if HullRationalTuning.evaluateAt e n U q (HullBisection.point S (2*j.n+1) (r+1))≤target
        then N.mk (2*j.n+1) else N.mk (2*j.n)) := by
  change (e,n,U,q,target,S,r+1,
    if decide (capOp.val ({e with scale:=pointOp.val (S,N.mk (j.n+j.n+1),r+1)},n,U,q)≤target)
    then N.mk (j.n+j.n+1) else N.mk (j.n+j.n))=_
  rw [pointOp_val,capOp_val]
  simp only [decide_eq_true_eq,show j.n+j.n=2*j.n by ring]
  rfl

private def init : Op BI BS :=
  fst.pair (snd.L.pair (snd.R.L.pair (snd.R.R.L.pair (snd.R.R.R.L.pair (snd.R.R.R.R.L.pair
    ((konst 0).pair (konst (N.mk 0))))))))

def state (x : BI) (r : ℕ) : BS :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,r,
    N.mk (HullBisection.index (HullRationalTuning.evaluateAt x.1 x.2.1 x.2.2.1 x.2.2.2.1)
      x.2.2.2.2.1 x.2.2.2.2.2.1 r))

theorem iterate_state (x : BI) (r : ℕ) : step.val^[r] (init.val x)=state x r := by
  induction r with
  | zero=>rfl
  | succ r ih=>
    rw [Function.iterate_succ_apply',ih]
    unfold state
    rw [step_val]
    simp only [HullBisection.index]
    split_ifs <;> rfl

attribute [local irreducible] step

private def W : P := .times (.k 3) (.plus .var (.k 2))

private theorem room (x : BI) (r : ℕ) (hr : r≤x.2.2.2.2.2.2) :
    (enc (state x r)).length≤W.atN ((enc (init.val x)).length+x.2.2.2.2.2.2) := by
  have lt:=HullBisection.index_lt (HullRationalTuning.evaluateAt x.1 x.2.1 x.2.2.1 x.2.2.2.1)
    x.2.2.2.2.1 x.2.2.2.2.2.1 r
  have bits : (enc (N.mk (HullBisection.index (HullRationalTuning.evaluateAt x.1 x.2.1 x.2.2.1
      x.2.2.2.1) x.2.2.2.2.1 x.2.2.2.2.2.1 r))).length≤r := by
    change (Nat.bits _).length ≤ r
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr lt
  have z : (enc (N.mk 0)).length=0 := rfl
  simp only [state,init,len_pair,len_nat] at *
  change _≤3*((enc (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,(0:ℕ),N.mk 0)).length+
    x.2.2.2.2.2.2+2)
  simp only [len_pair,len_nat,z]
  omega

def tuneRun : Op BI BS :=
  loop init snd.R.R.R.R.R step (fun x r=>step.val^[r] (init.val x)) W (fun _=>rfl)
    (fun _ _ _=>(Function.iterate_succ_apply' ..).symm)
    (fun x r h=>by
      rw [iterate_state]
      exact room x r h)

def tuneOp : Op BI ℚ :=
  let fin:=tuneRun
  ((fin.R.R.R.R.R.L).pair ((fin.R.R.R.R.R.R.R.comp twiceOne).pair (fin.R.R.R.R.R.R.L.add (konst 1)))).comp
    pointOp

theorem tuneOp_val (e : Edge) (n U q : ℕ) (target S : ℚ) (k : ℕ) :
    tuneOp.val (e,n,U,q,target,S,k)=HullRationalTuning.tune e n U q target S k := by
  let x : BI:=(e,n,U,q,target,S,k)
  change pointOp.val ((step.val^[k] (init.val x)).2.2.2.2.2.1,
    N.mk ((step.val^[k] (init.val x)).2.2.2.2.2.2.2.n+(step.val^[k] (init.val x)).2.2.2.2.2.2.2.n+1),
    (step.val^[k] (init.val x)).2.2.2.2.2.2.1+1)=_
  rw [iterate_state,pointOp_val]
  simp only [x,state,HullRationalTuning.tune,HullBisection.scale]
  congr 1
  ring

end MostLikelyDelaunay.HullMachineTune
