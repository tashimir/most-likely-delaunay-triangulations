-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachinePoly
import MostLikelyDelaunay.HullMachineFold
import MostLikelyDelaunay.BoxLists
import MostLikelyDelaunay.CellCandidates

namespace MostLikelyDelaunay.HullMachinePolyOps
open LayoutCode RationalMachine SamplerLoop HullMachineFold
open HullMachinePoly
open CompileUnary (tally)

variable {α β : Type} [Rep α] [Rep β]

theorem pair_inj (ha : Function.Injective (@enc α _)) (hb : Function.Injective (@enc β _)) :
    Function.Injective (@enc (α×β) _) := by
  intro p q h
  change CompilePair.pairWord (enc p.1) (enc p.2)=
    CompilePair.pairWord (enc q.1) (enc q.2) at h
  have parts (b : Bool) := congrArg (BuildCircuit.part b) h
  apply Prod.ext
  · apply ha
    simpa only [BuildCircuit.proj,ite_true] using parts true
  · apply hb
    simpa only [BuildCircuit.proj,Bool.false_eq_true,ite_false] using parts false

theorem keyInject : Function.Injective (@enc Key _) :=
  pair_inj injectNat (pair_inj injectNat (pair_inj injectNat (pair_inj injectNat injectNat)))

private def byTwo : GraphScan.Pass 1 :=
  ⟨fun q _=>if q=0 then (1,none) else (0,some true),fun _=>none⟩

private def half : ℕ → ℕ | n+2=>half n+1 | _=>0

private theorem half_eq (n : ℕ) : half n=n/2 := by
  induction n using half.induct with
  | case1 n ih=>rw [half,ih];omega
  | case2 n h=>
    cases n with
    | zero=>rfl
    | succ n=>cases n with
      | zero=>rfl
      | succ n=>exact (h n rfl).elim

private theorem scan2 (n : ℕ) : GraphScan.scan byTwo 0 (tally n)=tally (half n) := by
  induction n using half.induct with
  | case1 n ih=>exact congrArg (true::·) ih
  | case2 n h=>cases n with
    | zero=>rfl
    | succ n=>cases n with
      | zero=>rfl
      | succ n=>exact (h n rfl).elim

def halfOp : Op ℕ ℕ :=
  ⟨fun n=>n/2,GraphScan.machine byTwo,fun n=>
    ((GraphScan.execute_scan ..).trans (scan2 n)).trans (by rw [half_eq];rfl)⟩

def parityOp : Op ℕ ℕ :=
  ⟨fun n=>n%2,((var.pair (halfOp.add halfOp)).comp LayoutLists.sub).tm,fun n=>by
    rw [((var.pair (halfOp.add halfOp)).comp LayoutLists.sub).run]
    change tally (n-(n/2+n/2))=tally (n%2)
    rw [show n-(n/2+n/2)=n%2 by omega]⟩

def addKOp : Op (Key×Key) Key :=
  (fst.L.add snd.L).pair ((fst.R.L.add snd.R.L).pair ((fst.R.R.L.add snd.R.R.L).pair
    ((fst.R.R.R.L.add snd.R.R.R.L).pair (fst.R.R.R.R.add snd.R.R.R.R))))

theorem addKOp_val (k l : Key) : addKOp.val (k,l)=addK k l := rfl

private def rowOp : Op ((Key×ℚ)×(Key×ℚ)) (Key×ℚ) :=
  ((fst.L.pair snd.L).comp addKOp).pair (mul fst.R snd.R)

def prodLOp : Op (LPoly×LPoly) LPoly :=
  (snd.pair fst).comp (((snd.pair fst).comp rowOp.mapE).flatE)

theorem prodLOp_val (p q : LPoly) : prodLOp.val (p,q)=prodL p q := rfl

def entryOp : Op (Key×LPoly) ℚ :=
  sumWith (Op.test keyInject fst snd.L snd.R (konst 0))

theorem entryOp_val (e : Key) (l : LPoly) :
    entryOp.val (e,l)=(l.map fun t=>if t.1=e then t.2 else 0).sum := by
  rw [entryOp,sumWith_val]
  congr 1
  apply List.map_congr_left
  intro t _
  change (if e=t.1 then t.2 else 0)=_
  simp only [eq_comm]

def mulLOp : Op (List Key×LPoly×LPoly) LPoly :=
  let prod : Op (List Key×LPoly×LPoly) LPoly:=snd.comp prodLOp
  let one : Op (LPoly×Key) (Key×ℚ):=snd.pair ((snd.pair fst).comp entryOp)
  (prod.pair fst).comp one.mapE

theorem mulLOp_val (ks : List Key) (p q : LPoly) : mulLOp.val (ks,p,q)=mulL ks p q := by
  change ks.map (fun e=>(e,entryOp.val (e,prodL p q)))=_
  apply List.map_congr_left
  intro e _
  rw [entryOp_val]
  rfl

def boxOp : Op ℕ (List Key) :=
  let r : Op ℕ (List ℕ):=(var.add (konst 1)).comp LayoutFrameTools.range
  BoxLists.allPairs r (BoxLists.allPairs r (BoxLists.allPairs r
    (BoxLists.allPairs r r)))

private theorem allPairs_val {γ δ : Type} [Rep γ] [Rep δ] (xs : Op α (List γ)) (ys : Op α (List δ))
    (x : α) : (BoxLists.allPairs xs ys).val x=xs.val x ×ˢ ys.val x := by
  change (xs.val x).flatMap (fun b=>(ys.val x).map fun c=>(b,c))=_
  rfl

theorem boxOp_val (D : ℕ) : boxOp.val D=box D := by
  simp only [boxOp,allPairs_val]
  rfl

private def invSucc (c : Op (ℚ×Key) ℕ) : Op (ℚ×Key) ℚ :=
  divQ (konst 1) (add (c.comp rational) (konst 1))

private def weightCore : Op (ℚ×Key) ℚ :=
  let first : Op (ℚ×Key) ℕ:=snd.L
  mul (mul (invSucc snd.R.L) (mul (invSucc snd.R.R.L) (mul (invSucc snd.R.R.R.L)
    (invSucc snd.R.R.R.R)))) ((fst.pair (first.comp halfOp)).comp powQ)

private theorem weightCore_val (D : ℚ) (k : Key) :
    weightCore.val (D,k)=1/((k.2.1:ℚ)+1)*(1/((k.2.2.1:ℚ)+1)*(1/((k.2.2.2.1:ℚ)+1)*
      (1/((k.2.2.2.2:ℚ)+1))))*D^(k.1/2) := rfl

def evenWOp : Op (ℚ×Key) ℚ :=
  let par : Op (ℚ×Key) ℕ:=snd.L.comp parityOp
  Op.test injectNat par (konst 0) weightCore (konst 0)

def oddWOp : Op (ℚ×Key) ℚ :=
  let par : Op (ℚ×Key) ℕ:=snd.L.comp parityOp
  Op.test injectNat par (konst 1) weightCore (konst 0)

theorem evenWOp_val (D : ℚ) (k : Key) : evenWOp.val (D,k)=evenW D k := by
  change (if k.1%2=0 then weightCore.val (D,k) else 0)=_
  rw [weightCore_val]
  rfl

theorem oddWOp_val (D : ℚ) (k : Key) : oddWOp.val (D,k)=oddW D k := by
  change (if k.1%2=1 then weightCore.val (D,k) else 0)=_
  rw [weightCore_val]
  rfl

def momentsOp : Op (ℚ×LPoly) (ℚ×ℚ) :=
  let even : Op (ℚ×(Key×ℚ)) ℚ:=mul snd.R ((fst.pair snd.L).comp evenWOp)
  let odd : Op (ℚ×(Key×ℚ)) ℚ:=mul snd.R ((fst.pair snd.L).comp oddWOp)
  (sumWith even).pair (sumWith odd)

theorem momentsOp_val (D : ℚ) (l : LPoly) :
    momentsOp.val (D,l)=((l.map fun t=>t.2*evenW D t.1).sum,(l.map fun t=>t.2*oddW D t.1).sum) := by
  change ((l.map fun t=>t.2*evenWOp.val (D,t.1)).sum,(l.map fun t=>t.2*oddWOp.val (D,t.1)).sum)=_
  simp only [evenWOp_val,oddWOp_val]

theorem momentsOp_reduce (D : ℚ) (l : LPoly) :
    momentsOp.val (D,l)=HullQuadraticMoments.reduce D (toPoly l) := by
  rw [momentsOp_val,reduce_toPoly]

end MostLikelyDelaunay.HullMachinePolyOps
