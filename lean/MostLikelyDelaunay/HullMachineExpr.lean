-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachinePolyOps

namespace MostLikelyDelaunay.HullMachineExpr
open LayoutCode RationalMachine SamplerLoop HullEdgePolynomial
open HullMachinePoly HullMachinePolyOps

instance : Rep Edge := ⟨fun e=>enc (e.ax,e.ay,e.dx,e.dy,e.shift,e.scale)⟩

variable {α β : Type} [Rep α] [Rep β]

def Op.ofEq (o : Op α β) (f : α → β) (h : ∀ x,o.val x=f x) : Op α β :=
  ⟨f,o.tm,fun x=>(o.run x).trans (congrArg enc (h x))⟩

abbrev Tuple := ℚ×ℚ×ℚ×ℚ×ℚ×ℚ
def tuple (e : Edge) : Tuple := (e.ax,e.ay,e.dx,e.dy,e.shift,e.scale)

theorem enc_edge (e : Edge) : enc e=enc (tuple e) := rfl

private def field (o : Op Tuple ℚ) (f : Edge → ℚ) (h : ∀ e,o.val (tuple e)=f e) : Op Edge ℚ :=
  ⟨f,o.tm,fun e=>(o.run (tuple e)).trans (congrArg enc (h e))⟩

def axOp : Op Edge ℚ := field fst Edge.ax (fun _=>rfl)
def ayOp : Op Edge ℚ := field snd.L Edge.ay (fun _=>rfl)
def dxOp : Op Edge ℚ := field snd.R.L Edge.dx (fun _=>rfl)
def dyOp : Op Edge ℚ := field snd.R.R.L Edge.dy (fun _=>rfl)
def shiftOp : Op Edge ℚ := field snd.R.R.R.L Edge.shift (fun _=>rfl)
def scaleOp : Op Edge ℚ := field snd.R.R.R.R Edge.scale (fun _=>rfl)

def mkEdge : Op Tuple Edge :=
  ⟨fun t=>⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2⟩,var.tm,fun t=>var.run t⟩

inductive Tm (X : Type) [Rep X] where
  | c : Op X ℚ → Tm X
  | var : Fin 5 → Tm X
  | add : Tm X → Tm X → Tm X
  | mul : Tm X → Tm X → Tm X

variable {X : Type} [Rep X]

def Tm.eval : Tm X → X → Expression
  | .c f,x=>.c (f.val x)
  | .var i,_=>.var i
  | .add a b,x=>.add (a.eval x) (b.eval x)
  | .mul a b,x=>.mul (a.eval x) (b.eval x)

def Tm.op : Tm X → Op X LPoly
  | .c f=>BoxLists.singletonC ((konst ((0,0,0,0,0):Key)).pair f)
  | .var i=>konst [(unitKey i,1)]
  | .add a b=>(a.op.pair b.op).comp LayoutLists.app
  | .mul a b=>(a.op.pair b.op).comp prodLOp

theorem Tm.op_val (t : Tm X) (x : X) : t.op.val x=exprL (t.eval x) := by
  induction t with
  | c f=>rfl
  | var i=>rfl
  | add a b ha hb=>
    change a.op.val x++b.op.val x=exprL (a.eval x)++exprL (b.eval x)
    rw [ha,hb]
  | mul a b ha hb=>
    change prodL (a.op.val x) (b.op.val x)=prodL (exprL (a.eval x)) (exprL (b.eval x))
    rw [ha,hb]

abbrev In := Edge×ℕ

private def kq (q : ℚ) : Tm In := .c (konst q)
private def leaf (o : Op In ℚ) (f : In → ℚ) (h : ∀ x,o.val x=f x) : Tm In := .c (Op.ofEq o f h)
private def rq : Op In ℚ := snd.comp rational
private def eq (o : Op Edge ℚ) : Op In ℚ := fst.comp o

private def negT (x : Tm In) : Tm In := .mul (kq (-1)) x
private def subT (a b : Tm In) : Tm In := .add a (negT b)
private def HT : Tm In := .mul (leaf rq (fun x=>(x.2:ℚ)) (fun _=>rfl)) (.var 1)
private def VT : Tm In :=
  .mul (leaf rq (fun x=>(x.2:ℚ)) (fun _=>rfl)) (subT (.mul (kq 2) (.var 2)) (kq 1))
private def sqT (a : Tm In) : Tm In := .mul a a

private def DOp : Op In ℚ := add (mul (eq dxOp) (eq dxOp)) (mul (eq dyOp) (eq dyOp))

private theorem D_val (x : In) : DOp.val x=D x.1 := by
  change x.1.dx*x.1.dx+x.1.dy*x.1.dy=x.1.dx^2+x.1.dy^2
  ring

private def coordT (a t n : Op Edge ℚ) (fa ft fn : Edge → ℚ) (ha : ∀ e,a.val e=fa e)
    (ht : ∀ e,t.val e=ft e) (hn : ∀ e,n.val e=fn e) : Tm In :=
  .add (.add (leaf (eq a) (fun x=>fa x.1) (fun x=>ha x.1))
    (.mul (.mul (subT (kq 1) (.var 3)) (subT (.var 4) (kq (1/2)))) (leaf (eq t) (fun x=>ft x.1) (fun x=>ht x.1))))
    (.mul (.mul (.mul (.var 3) (leaf (eq scaleOp) (fun x=>x.1.scale) (fun _=>rfl))) (.var 0))
      (.add (.mul HT (leaf (divQ (eq n) DOp) (fun x=>fn x.1/D x.1)
          (fun x=>by change n.val x.1/DOp.val x=_;rw [hn,D_val])))
        (.mul VT (leaf (divQ (eq t) DOp) (fun x=>ft x.1/D x.1)
          (fun x=>by change t.val x.1/DOp.val x=_;rw [ht,D_val])))))

private def negDx : Op Edge ℚ := neg dxOp

def argT : Tm In :=
  .mul (kq (-1/2)) (.add (.add (.add
    (sqT (subT HT (leaf (eq shiftOp) (fun x=>x.1.shift) (fun _=>rfl))))
    (sqT VT))
    (sqT (coordT axOp dxOp dyOp Edge.ax Edge.dx Edge.dy (fun _=>rfl) (fun _=>rfl) (fun _=>rfl))))
    (sqT (coordT ayOp dyOp negDx Edge.ay Edge.dy (fun e=> -e.dx) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl))))

def preT : Tm In :=
  .mul (.mul (.mul (leaf (mul (mul (konst 2) (mul rq rq)) (eq scaleOp)) (fun x=>2*(x.2:ℚ)^2*x.1.scale)
      (fun x=>by change 2*((x.2:ℚ)*(x.2:ℚ))*x.1.scale=_;ring)) (.var 0)) HT) (subT (kq 1) (.var 3))

theorem argT_eval (e : Edge) (R : ℕ) : argT.eval (e,R)=arg e R := rfl

theorem preT_eval (e : Edge) (R : ℕ) : preT.eval (e,R)=pre e R := rfl

def argOp : Op In LPoly := argT.op

def preOp : Op In LPoly := preT.op

theorem argOp_val (e : Edge) (R : ℕ) : argOp.val (e,R)=exprL (arg e R) := by
  rw [argOp,Tm.op_val,argT_eval]

theorem preOp_val (e : Edge) (R : ℕ) : preOp.val (e,R)=exprL (pre e R) := by
  rw [preOp,Tm.op_val,preT_eval]

theorem argOp_poly (e : Edge) (R : ℕ) : toPoly (argOp.val (e,R))=(arg e R).poly := by
  rw [argOp_val,toPoly_exprL]

theorem preOp_poly (e : Edge) (R : ℕ) : toPoly (preOp.val (e,R))=(pre e R).poly := by
  rw [preOp_val,toPoly_exprL]

end MostLikelyDelaunay.HullMachineExpr
