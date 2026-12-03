-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachineTaylorLoop
import MostLikelyDelaunay.HullMachinePhi
import MostLikelyDelaunay.BinarySearch
import MostLikelyDelaunay.SiteWidth

namespace MostLikelyDelaunay.HullMachineCap
open LayoutCode RationalMachine SamplerLoop HullEdgePolynomial
open HullMachinePoly HullMachinePolyOps HullMachineExpr HullMachineTaylor
open HullMachineTaylorLoop HullMachinePhi BinaryOps
open CellCandidates (mulU)

def natQ : Op N ℚ := RationalMachine.lift ((var.pair (konst (N.mk 0))).pair (konst (N.mk 1)))
    (fun z : N=>(z.n:ℚ)) (by intro z;exact ⟨Nat.one_ne_zero,by change ((z.n:ℚ)-0)/1=_;simp⟩)

private def sqTest : Op ((N×N)×N) Bool :=
  (((snd.pair snd).comp BinaryMul.product).pair fst.L).comp leOp

private theorem sq_law (p : N×N) (k : N) (_ : 0<k.n) : sqTest.val (p,k)=true ↔ k.n≤Nat.sqrt p.1.n := by
  change decide (k.n*k.n≤p.1.n)=true ↔ _
  rw [decide_eq_true_iff,Nat.le_sqrt]

def sqrtOp : Op (N×N) N :=
  ⟨fun p=>⟨Nat.sqrt p.1.n⟩,BinarySearch.machine sqTest,
    fun p=>BinarySearch.exact sqTest (fun p=>Nat.sqrt p.1.n) sq_law (fun _=>Nat.sqrt_le_self _) p⟩

def rootOp : Op (ℕ×ℕ) ℚ :=
  let scaled : Op (ℕ×ℕ) N:=
    ((fst.comp MarkAxis.binary).pair ((snd.add snd).comp BinarySearch.power)).comp
      BinaryMul.product
  let root : Op (ℕ×ℕ) N:=(scaled.pair (konst (N.mk 0))).comp sqrtOp
  divQ (root.comp natQ) ((snd.comp BinarySearch.power).comp natQ)

theorem rootOp_val (n p : ℕ) : rootOp.val (n,p)=HullRadicals.rootApprox n p := by
  change ((Nat.sqrt (n*2^(p+p)):ℕ):ℚ)/((2^p:ℕ):ℚ)=_
  unfold HullRadicals.rootApprox
  rw [show n*2^(p+p)=n*(2^p)^2 by ring]
  push_cast
  rfl

def normalOp : Op ℕ ℚ :=
  let K : Op ℕ ℕ:=var.add (konst 10)
  divQ (konst 1) (mul (konst 2) (((K.comp rational).pair (K.comp termsB)).comp SamplerSeries.sums))

theorem normalOp_val (p : ℕ) : normalOp.val p=HullRadicals.normalApprox p := by
  change 1/(2*SamplerSeries.partialSum (((p+10:ℕ)):ℚ) (termsB.val (p+10)))=_
  rw [termsB_val]
  rfl

private theorem frac_sum (q : ℚ) :
    (SiteRead.fraction q).1.1.n+(SiteRead.fraction q).1.2.n=q.num.natAbs := by
  unfold SiteRead.fraction
  split <;> simp

def numSize : Op ℚ ℕ := (physical.comp ((fst.L.pair fst.R).comp plus)).comp SiteWidth.digits

theorem numSize_val (q : ℚ) : numSize.val q=q.num.natAbs.size := by
  rw [show numSize.val q=SiteWidth.digits.val
    ⟨(SiteRead.fraction q).1.1.n+(SiteRead.fraction q).1.2.n⟩ from rfl,
    SiteWidth.digits_val,frac_sum]

def sizeSucc : Op ℕ ℕ := ((var.add (konst 1)).comp MarkAxis.binary).comp SiteWidth.digits

theorem sizeSucc_val (n : ℕ) : sizeSucc.val n=(n+1).size := SiteWidth.digits_val _

def maxU : Op (ℕ×ℕ) ℕ := LayoutLists.choose LayoutLists.le snd fst

theorem maxU_val (a b : ℕ) : maxU.val (a,b)=max a b := by
  change (if decide (a≤b) then b else a)=max a b
  rw [max_def]
  by_cases h : a≤b <;> simp [h]

def wordOp : Op (ℚ×ℚ×ℕ) ℕ :=
  ((((fst.comp numSize).pair (snd.L.comp numSize)).comp maxU).pair (snd.R.comp sizeSucc)).comp maxU

theorem wordOp_val (A B : ℚ) (n : ℕ) : wordOp.val (A,B,n)=HullOracle.word A B n := by
  change maxU.val (maxU.val (numSize.val A,numSize.val B),sizeSucc.val n)=_
  rw [numSize_val,numSize_val,sizeSucc_val,maxU_val,maxU_val]
  rfl

def valueOp : Op (ℚ×ℚ×ℕ×ℕ×ℕ) ℚ :=
  let kk : Op (ℚ×ℚ×ℕ×ℕ×ℕ) ℕ:=(snd.R.R.L.add (snd.R.R.R.add snd.R.R.R)).add (konst 8)
  let na:=kk.comp normalOp
  let ra:=(snd.R.L.pair kk).comp rootOp
  mul (mul (mul na na) (mul na na)) (add fst (mul snd.L ra))

theorem valueOp_val (A B : ℚ) (n j w : ℕ) :
    valueOp.val (A,B,n,j,w)=HullMomentRounding.value A B n j w := by
  change normalOp.val (j+(w+w)+8)*normalOp.val (j+(w+w)+8)*
      (normalOp.val (j+(w+w)+8)*normalOp.val (j+(w+w)+8))*(A+B*rootOp.val (n,j+(w+w)+8))=_
  rw [normalOp_val,rootOp_val]
  unfold HullMomentRounding.value HullMomentRounding.digits
  rw [show j+(w+w)+8=j+2*w+8 by ring]
  ring

attribute [local irreducible] taylorOp preOp momentsOp prodLOp evalB wordOp valueOp

abbrev CI := Edge×ℕ×ℕ×ℕ

def dOp : Op Edge ℚ := add (mul dxOp dxOp) (mul dyOp dyOp)

theorem dOp_val (e : Edge) : dOp.val e=D e := by
  change e.dx*e.dx+e.dy*e.dy=e.dx^2+e.dy^2
  ring

attribute [local irreducible] dOp

private def jOp : Op CI ℕ := snd.R.R.add (konst 5)
private def ROp : Op CI ℕ := ((konst 10).pair (jOp.add (konst 12))).comp mulU
private def KOp : Op CI ℕ :=
  let base:=((snd.R.L.add ROp).add jOp).add (konst 3)
  let sq:=(base.pair base).comp mulU
  ((konst 16).pair ((sq.pair sq).comp mulU)).comp mulU
private def kOp : Op CI ℕ :=
  let K2:=(KOp.pair KOp).comp mulU
  ((K2.add K2).add (KOp.add KOp)).add (konst 7)

private theorem R_val (x : CI) :
    ROp.val x=HullCapTail.radius (HullOracle.stable_precision x.2.2.2+2) := by
  change 10*(x.2.2.2+5+12)=10*((x.2.2.2+5+2)+10)
  ring

private theorem K_val (x : CI) :
    KOp.val x=HullCapIntegral.budget x.2.2.1 (ROp.val x) (HullOracle.stable_precision x.2.2.2+2) := by
  change 16*((x.2.2.1+ROp.val x+(x.2.2.2+5)+3)*(x.2.2.1+ROp.val x+(x.2.2.2+5)+3)*
    ((x.2.2.1+ROp.val x+(x.2.2.2+5)+3)*(x.2.2.1+ROp.val x+(x.2.2.2+5)+3)))=
    16*(x.2.2.1+ROp.val x+(x.2.2.2+5+2)+1)^4
  ring

private theorem k_val (x : CI) : kOp.val x=TaylorBounds.degree (KOp.val x) := by
  change KOp.val x*KOp.val x+KOp.val x*KOp.val x+(KOp.val x+KOp.val x)+7=
    2*KOp.val x^2+2*KOp.val x+7
  ring

private def taylorPart : Op CI LPoly := (fst.pair (ROp.pair kOp)).comp taylorOp
private def prePart : Op CI LPoly := (fst.pair ROp).comp preOp

def momentPart : Op CI (ℚ×ℚ) :=
  ((fst.comp dOp).pair ((prePart.pair taylorPart).comp prodLOp)).comp momentsOp

theorem momentPart_val (x : CI) :
    momentPart.val x=HullQuadraticMoments.reduce (D x.1)
      (approximation x.1 (ROp.val x) (kOp.val x)) := by
  have h : momentPart.val x=momentsOp.val (dOp.val x.1,prodLOp.val (preOp.val (x.1,ROp.val x),
      taylorOp.val (x.1,ROp.val x,kOp.val x))) := rfl
  rw [h,prodLOp_val,momentsOp_reduce,dOp_val,toPoly_prodL,preOp_poly,taylorOp_val,
    toPoly_dense (box_nodup _) (covers_box (deg_taylor _ _ _))]
  rfl

attribute [local irreducible] momentPart

def capOp : Op CI ℚ :=
  let mo:=momentPart
  let w : Op CI ℕ:=(mo.L.pair (mo.R.pair snd.L)).comp wordOp
  let v : Op CI ℚ:=(mo.L.pair (mo.R.pair (snd.L.pair (jOp.pair w)))).comp valueOp
  divQ v (((jOp.add (konst 7)).pair (fst.comp shiftOp)).comp evalB)

theorem capOp_val (e : Edge) (n U q : ℕ) : capOp.val (e,n,U,q)=HullExecutable.capValue e n U q := by
  rw [HullExecutable.correct]
  have m:=momentPart_val (e,n,U,q)
  rw [k_val,K_val,R_val] at m
  have h : capOp.val (e,n,U,q)=valueOp.val ((momentPart.val (e,n,U,q)).1,(momentPart.val (e,n,U,q)).2,n,q+5,
      wordOp.val ((momentPart.val (e,n,U,q)).1,(momentPart.val (e,n,U,q)).2,n))/evalB.val (q+5+7,e.shift) := rfl
  rw [h,valueOp_val,wordOp_val,m,←evaluator_pow]
  rfl

theorem capOp_machine (e : Edge) (n U q : ℕ) :
    (WordMachine.execute capOp.tm (enc (e,n,U,q)) []).val=
      enc (HullExecutable.capValue e n U q) :=
  (capOp.run _).trans (congrArg enc (capOp_val e n U q))

end MostLikelyDelaunay.HullMachineCap
