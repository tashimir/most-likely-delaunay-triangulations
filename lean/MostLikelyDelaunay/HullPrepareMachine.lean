-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullPrepareGeometry
import MostLikelyDelaunay.HullPrepareTargets
import MostLikelyDelaunay.GridTheorem

namespace MostLikelyDelaunay.HullPrepareMachine
open TMCall LayoutCode RationalMachine BinaryOps
open HullEdgePolynomial HullSpec HullPrepareGeometry HullPrepareTargets
open LayoutFrameTools (range)

abbrev Inp := List N × N

def input (a : List ℕ) (T : ℕ) : Inp := (a.map N.mk,N.mk T)

abbrev Tup := ℕ×ℕ×ℕ×ℕ×ℚ×ℚ×List ℚ×List ℚ×List (ℚ×ℚ)×ℚ×ℕ×ℕ×ℕ

def toTup (I : HullInstance) : Tup :=
  (I.m,I.U,I.k,I.q,I.beta,I.probe,I.shifts,I.scales,I.centres,I.tau,I.jitterBox,I.jitterScale,
    I.jitterError)

instance repHullInstance : Rep HullInstance := ⟨fun I=>enc (toTup I)⟩

theorem enc_instance (I : HullInstance) : enc I=enc (toTup I) := rfl

theorem map_mk_n (a : List ℕ) : (a.map N.mk).map N.n=a := by
  induction a with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,ih]

theorem getD_mk (a : List ℕ) (i : ℕ) : ((a.map N.mk).getD i (N.mk 0)).n=a.getD i 0 := by
  induction a generalizing i with
  | nil=>simp
  | cons x xs _=>cases i <;> simp

def mIn : Op Inp ℕ := fst.comp length

theorem mIn_val (a : List ℕ) (T : ℕ) : mIn.val (input a T)=a.length :=
  List.length_map ..

def parIn : Op Inp Par := (mIn.comp uOp).pair (mIn.pair (fst.comp sumN))

theorem parIn_val (a : List ℕ) (T : ℕ) :
    parIn.val (input a T)=(100*(a.length+1)^2,a.length,N.mk a.sum) := by
  change (100*(mIn.val (input a T)+1)^2,mIn.val (input a T),N.mk ((a.map N.mk).map N.n).sum)=_
  rw [mIn_val,map_mk_n]

theorem par_comp {β : Type} [Rep β] (o : Op Par β) (a : List ℕ) (T : ℕ) :
    (parIn.comp o).val (input a T)=o.val (100*(a.length+1)^2,a.length,N.mk a.sum) := by
  change o.val (parIn.val (input a T))=_
  rw [parIn_val]

def qIn : Op Inp ℕ := parIn.comp precOp

theorem qIn_val (a : List ℕ) (T : ℕ) : qIn.val (input a T)=precisionOf a := par_comp precOp a T

theorem lambda_val (a : List ℕ) (T : ℕ) : (parIn.comp lambdaOp).val (input a T)=lambdaOf a :=
  par_comp lambdaOp a T

def nIn : Op Inp ℕ := (cmul 2 mIn).add (konst 4)

theorem nIn_val (a : List ℕ) (T : ℕ) : nIn.val (input a T)=2*a.length+4 := by
  change 2*mIn.val (input a T)+4=_
  rw [mIn_val]

def boxOp : Op ℕ ℕ := ofEq (cmul 20 (sqU (var.add (konst 1)))) (fun m=>20*(m+1)^2)
  (fun m=>by change 20*((m+1)*(m+1))=_; ring)

def boxIn : Op Inp ℕ := mIn.comp boxOp

theorem boxIn_val (a : List ℕ) (T : ℕ) : boxIn.val (input a T)=20*(a.length+1)^2 := by
  change 20*(mIn.val (input a T)+1)^2=_
  rw [mIn_val]

def tauIn : Op Inp ℚ := (boxIn.pair ((parIn.comp scaleBitsOp).pair (qIn.pair nIn))).comp jitterOp

theorem tauIn_val (a : List ℕ) (T : ℕ) :
    tauIn.val (input a T)=HullJitterBits.jitter (20*(a.length+1)^2)
      (scaleBits (100*(a.length+1)^2) a.length a.sum) (precisionOf a) (2*a.length+4) := by
  change HullJitterBits.jitter (boxIn.val (input a T)) ((parIn.comp scaleBitsOp).val (input a T))
    (qIn.val (input a T)) (nIn.val (input a T))=_
  rw [boxIn_val,par_comp,qIn_val,nIn_val]
  rfl

def ProbeSpec (probeOp : Op (ℕ×ℕ) ℚ) : Prop :=
  ∀ m q,probeOp.val (m,q)=HullTargets.probe m q

def ShiftsSpec (shiftsOp : Op ((ℚ×ℚ×N×ℕ)×List N) (List ℚ)) : Prop :=
  ∀ (a : List ℕ) (T q : ℕ) (ℓ : ℚ),
    shiftsOp.val ((HullTargets.probe a.length q,ℓ,N.mk T,q),a.map N.mk)=
      HullTargets.shifts a T q ℓ

def ScaleSpec (scaleOp : Op (Edge×ℕ×ℕ×ℕ×N×N) ℚ) : Prop :=
  ∀ (e : Edge) (n U m : ℕ) (A b : N),scaleOp.val (e,n,U,m,A,b)=HullItemScale.result e n U m A.n b.n

section
variable (probeOp : Op (ℕ×ℕ) ℚ) (shiftsOp : Op ((ℚ×ℚ×N×ℕ)×List N) (List ℚ))
  (scaleOp : Op (Edge×ℕ×ℕ×ℕ×N×N) ℚ)

def probeIn : Op Inp ℚ := (mIn.pair qIn).comp probeOp

theorem probeIn_val (hp : ProbeSpec probeOp) (a : List ℕ) (T : ℕ) :
    (probeIn probeOp).val (input a T)=probeOf a T := by
  change probeOp.val (mIn.val (input a T),qIn.val (input a T))=_
  rw [hp,mIn_val,qIn_val]
  rfl

def shiftsIn : Op Inp (List ℚ) :=
  (((probeIn probeOp).pair ((parIn.comp lambdaOp).pair (snd.pair qIn))).pair fst).comp shiftsOp

theorem shiftsIn_val (hp : ProbeSpec probeOp) (hs : ShiftsSpec shiftsOp) (a : List ℕ) (T : ℕ) :
    (shiftsIn probeOp shiftsOp).val (input a T)=shiftsOf a T := by
  change shiftsOp.val (((probeIn probeOp).val (input a T),(parIn.comp lambdaOp).val (input a T),
    N.mk T,qIn.val (input a T)),a.map N.mk)=_
  rw [probeIn_val probeOp hp,lambda_val,qIn_val]
  exact hs a T (precisionOf a) (lambdaOf a)

abbrev SE := (List ℚ × List N) × Par

def scaleItem : Op (SE×ℕ) ℚ :=
  let par : Op (SE×ℕ) Par:=fst.R
  let m : Op (SE×ℕ) ℕ:=par.R.L
  let i : Op (SE×ℕ) ℕ:=snd
  let di:=(i.pair fst.L.L).comp (getOp 0)
  let ai:=(i.pair fst.L.R).comp (getOp (N.mk 0))
  let e:=(m.pair (i.pair di)).comp edgeOp
  let n:=(m.pair i).comp edgeSqOp
  (e.pair (n.pair (par.L.pair (m.pair (par.R.R.pair ai))))).comp scaleOp

def scalesIn : Op Inp (List ℚ) :=
  ((((shiftsIn probeOp shiftsOp).pair fst).pair parIn).pair (mIn.comp range)).comp
    (scaleItem scaleOp).mapE

def scalesOf (a : List ℕ) (T : ℕ) : List ℚ :=
  (List.range a.length).map fun i=>
    HullItemScale.result (edgeQ a.length i ((shiftsOf a T).getD i 0)) (edgeSq a.length i)
      (100*(a.length+1)^2) a.length a.sum (a.getD i 0)

theorem scalesIn_val (hp : ProbeSpec probeOp) (hs : ShiftsSpec shiftsOp) (hsc : ScaleSpec scaleOp)
    (a : List ℕ) (T : ℕ) : (scalesIn probeOp shiftsOp scaleOp).val (input a T)=scalesOf a T := by
  change (List.range (mIn.val (input a T))).map (fun i=>(scaleItem scaleOp).val
    ((((shiftsIn probeOp shiftsOp).val (input a T),a.map N.mk),parIn.val (input a T)),i))=_
  rw [mIn_val,shiftsIn_val probeOp shiftsOp hp hs,parIn_val]
  apply List.map_congr_left
  intro i _
  change scaleOp.val (edgeQ a.length i ((shiftsOf a T).getD i 0),edgeSq a.length i,
    100*(a.length+1)^2,a.length,N.mk a.sum,(a.map N.mk).getD i (N.mk 0))=_
  exact (hsc _ _ _ _ _ _).trans (congrArg (HullItemScale.result (edgeQ a.length i
    ((shiftsOf a T).getD i 0)) (edgeSq a.length i) (100*(a.length+1)^2) a.length a.sum) (getD_mk a i))

abbrev CE := (List ℚ × List ℚ) × ℕ × ℕ

def centreItem : Op (CE×ℕ) (ℚ×ℚ) :=
  let i : Op (CE×ℕ) ℕ:=snd
  let di:=(i.pair fst.L.L).comp (getOp 0)
  let si:=(i.pair fst.L.R).comp (getOp 0)
  (fst.R.L.pair (i.pair (di.pair (si.pair fst.R.R)))).comp centreOp

def centresIn : Op Inp (List (ℚ×ℚ)) :=
  ((((shiftsIn probeOp shiftsOp).pair (scalesIn probeOp shiftsOp scaleOp)).pair
    (mIn.pair (qIn.add nIn))).pair (mIn.comp range)).comp centreItem.mapE

theorem centresIn_val (hp : ProbeSpec probeOp) (hs : ShiftsSpec shiftsOp) (hsc : ScaleSpec scaleOp)
    (a : List ℕ) (T : ℕ) : (centresIn probeOp shiftsOp scaleOp).val (input a T)=
      (List.range a.length).map fun i=>candidateCentre a.length i ((shiftsOf a T).getD i 0)
        ((scalesOf a T).getD i 0) (precisionOf a+(2*a.length+4)) := by
  change (List.range (mIn.val (input a T))).map (fun i=>centreItem.val
    ((((shiftsIn probeOp shiftsOp).val (input a T),(scalesIn probeOp shiftsOp scaleOp).val (input a T)),
      mIn.val (input a T),qIn.val (input a T)+nIn.val (input a T)),i))=_
  rw [mIn_val,shiftsIn_val probeOp shiftsOp hp hs,scalesIn_val probeOp shiftsOp scaleOp hp hs hsc,
    qIn_val,nIn_val]
  rfl

def prepareOp : Op Inp Tup :=
  mIn.pair ((mIn.comp uOp).pair ((parIn.comp kOp).pair (qIn.pair ((parIn.comp betaOp).pair
    ((probeIn probeOp).pair ((shiftsIn probeOp shiftsOp).pair ((scalesIn probeOp shiftsOp scaleOp).pair
      ((centresIn probeOp shiftsOp scaleOp).pair (tauIn.pair (boxIn.pair
        ((parIn.comp scaleBitsOp).pair qIn)))))))))))

theorem prepareOp_val (hp : ProbeSpec probeOp) (hs : ShiftsSpec shiftsOp) (hsc : ScaleSpec scaleOp)
    (a : List ℕ) (T : ℕ) :
    (prepareOp probeOp shiftsOp scaleOp).val (input a T)=
      toTup (HullPreparation probeOf shiftsOf a T) := by
  change (mIn.val (input a T),100*(mIn.val (input a T)+1)^2,(parIn.comp kOp).val (input a T),
    qIn.val (input a T),(parIn.comp betaOp).val (input a T),(probeIn probeOp).val (input a T),
    (shiftsIn probeOp shiftsOp).val (input a T),(scalesIn probeOp shiftsOp scaleOp).val (input a T),
    (centresIn probeOp shiftsOp scaleOp).val (input a T),tauIn.val (input a T),boxIn.val (input a T),
    (parIn.comp scaleBitsOp).val (input a T),qIn.val (input a T))=_
  rw [centresIn_val probeOp shiftsOp scaleOp hp hs hsc,scalesIn_val probeOp shiftsOp scaleOp hp hs hsc,
    shiftsIn_val probeOp shiftsOp hp hs,probeIn_val probeOp hp,tauIn_val,boxIn_val,par_comp,par_comp,
    par_comp,qIn_val,mIn_val]
  rfl

end

theorem op_halts {α β : Type} [Rep α] [Rep β] (op : Op α β) :
    ∃ (R : Routine) (C d : ℕ),∀ x : α,
      GridTheorem.Halted R (enc x) (C*((enc x).length+1)^d) (enc (op.val x)) := by
  obtain ⟨C,d,time⟩:=CellHalting.polynomial_steps op.tm
  refine ⟨CellHalting.routine op.tm,C,d,fun x=>?_⟩
  obtain ⟨n,last,hn,path,halt,out⟩:=time (enc x) []
  exact ⟨n,last,by simpa using hn,path,halt,out.trans (op.run x)⟩

theorem prepare_halts (probeOp : Op (ℕ×ℕ) ℚ) (shiftsOp : Op ((ℚ×ℚ×N×ℕ)×List N) (List ℚ))
    (scaleOp : Op (Edge×ℕ×ℕ×ℕ×N×N) ℚ)
    (hp : ProbeSpec probeOp) (hs : ShiftsSpec shiftsOp) (hsc : ScaleSpec scaleOp) :
    ∃ (R : Routine) (C k : ℕ),∀ (a : List ℕ) (T : ℕ),
      GridTheorem.Halted R (enc (input a T)) (C*((enc (input a T)).length+1)^k)
        (enc (HullPreparation probeOf shiftsOf a T)) := by
  obtain ⟨R,C,k,h⟩:=op_halts (prepareOp probeOp shiftsOp scaleOp)
  refine ⟨R,C,k,fun a T=>?_⟩
  have t:=h (input a T)
  rw [prepareOp_val probeOp shiftsOp scaleOp hp hs hsc] at t
  exact t

private def vertexItem : Op ((ℕ×ℚ)×ℕ) ((ℚ×ℚ)×ℚ) := ((fst.L.pair snd).comp lowerOp).pair fst.R
private def candidateItem : Op ((List (ℚ×ℚ)×List ℚ)×ℕ) ((ℚ×ℚ)×ℚ) :=
  ((snd.pair fst.L).comp (getOp (0,0))).pair ((snd.pair fst.R).comp (getOp 0))
private def cat {α γ : Type} [Rep α] [Rep γ] (x y : Op α (List γ)) : Op α (List γ) :=
  (x.pair y).comp LayoutLists.app

def sitesOp : Op Tup (List ((ℚ×ℚ)×ℚ)) :=
  let m : Op Tup ℕ:=fst
  let tau : Op Tup ℚ:=snd.R.R.R.R.R.R.R.R.L
  let scales : Op Tup (List ℚ):=snd.R.R.R.R.R.R.L
  let centres : Op Tup (List (ℚ×ℚ)):=snd.R.R.R.R.R.R.R.L
  let verts:=((m.pair tau).pair ((m.add (konst 1)).comp range)).comp vertexItem.mapE
  let two:=(((m.comp upperRightOp).pair tau).pair ((((m.comp upperLeftOp).pair tau).pair
    (konst ([]:List ((ℚ×ℚ)×ℚ)))).comp cons)).comp cons
  let cands:=((centres.pair scales).pair (m.comp range)).comp candidateItem.mapE
  let probe:=(((m.comp probeCentreOp).pair (konst (1:ℚ))).pair (konst ([]:List ((ℚ×ℚ)×ℚ)))).comp cons
  cat (cat (cat verts two) cands) probe

theorem sitesOp_val (I : HullInstance) : sitesOp.val (toTup I)=I.sites := rfl

theorem sites_halts (probeOp : Op (ℕ×ℕ) ℚ) (shiftsOp : Op ((ℚ×ℚ×N×ℕ)×List N) (List ℚ))
    (scaleOp : Op (Edge×ℕ×ℕ×ℕ×N×N) ℚ)
    (hp : ProbeSpec probeOp) (hs : ShiftsSpec shiftsOp) (hsc : ScaleSpec scaleOp) :
    ∃ (R : Routine) (C k : ℕ),∀ (a : List ℕ) (T : ℕ),
      GridTheorem.Halted R (enc (input a T)) (C*((enc (input a T)).length+1)^k)
        (enc (HullPreparation probeOf shiftsOf a T).sites) := by
  obtain ⟨R,C,k,h⟩:=op_halts ((prepareOp probeOp shiftsOp scaleOp).comp sitesOp)
  refine ⟨R,C,k,fun a T=>?_⟩
  have t:=h (input a T)
  change GridTheorem.Halted R _ _ (enc (sitesOp.val ((prepareOp probeOp shiftsOp scaleOp).val
    (input a T)))) at t
  rw [prepareOp_val probeOp shiftsOp scaleOp hp hs hsc,sitesOp_val] at t
  exact t

end MostLikelyDelaunay.HullPrepareMachine
