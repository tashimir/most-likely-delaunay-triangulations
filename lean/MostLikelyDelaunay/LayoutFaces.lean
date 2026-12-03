-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.LayoutIndex
import MostLikelyDelaunay.GridEdgeListProducer

namespace MostLikelyDelaunay.LayoutFaces
open LayoutCode LayoutIndex WordMachine CompileLists CompileUnary
open GridEdgeListProducer

theorem bank_inj (a : α → Word) (inj : Function.Injective a) :
    Function.Injective (pack a) := by
  intro xs
  induction xs with
  | nil=>
    intro ys h
    cases ys with
    | nil=>rfl
    | cons v vs=>
      have z:=congrArg List.length h
      change 0=(TMRegisterScan.record (a v)++_).length at z
      rw [List.length_append,Bootstrap.record_size] at z
      omega
  | cons x xs ih=>
    intro ys h
    cases ys with
    | nil=>
      have z:=congrArg List.length h
      change (TMRegisterScan.record (a x)++_).length=0 at z
      rw [List.length_append,Bootstrap.record_size] at z
      omega
    | cons y ys=>
      change CompilePair.pairWord (a x) (pack a xs)=CompilePair.pairWord (a y) (pack a ys) at h
      have parts (b : Bool) := congrArg (BuildCircuit.part b) h
      have left : a x=a y:=by simpa only [BuildCircuit.proj,ite_true] using parts true
      have right : pack a xs=pack a ys:=by simpa only [BuildCircuit.proj,Bool.false_eq_true,ite_false] using parts false
      rw [inj left,ih right]

theorem arc_inj : Function.Injective (@enc Arc _) := by
  intro p q h
  change CompilePair.pairWord (tally p.1) (tally p.2)=CompilePair.pairWord (tally q.1) (tally q.2) at h
  have parts (b : Bool) := congrArg (BuildCircuit.part b) h
  apply Prod.ext
  · apply injectNat
    change tally p.1=tally q.1
    simpa only [BuildCircuit.proj,ite_true] using parts true
  · apply injectNat
    change tally p.2=tally q.2
    simpa only [BuildCircuit.proj,Bool.false_eq_true,ite_false] using parts false

def listPair : Op (ℕ×List ℕ) (List Arc) := (fst.pair snd).mapE
def arcs : Op Rotation (List Arc) := ((konst (0:ℕ)).pair var).comp ((snd.comp listPair).flatE)

theorem arcs_value (rs : Rotation) : arcs.val rs=arcRows rs := by rfl

def twice : Op (List ℕ) (List ℕ) where
  val xs:=xs++xs
  tm:=PrecisionWords.cat BuildCircuit.input.machine BuildCircuit.input.machine
  run xs:=by
    rw [PrecisionWords.cat_ok,BuildCircuit.input.correct,BuildCircuit.val_input]
    exact (pack_append enc xs xs).symm

private theorem skipped (a : ℕ) (xs : List ℕ) :
    xs.dropWhile (fun b=>b != a)=xs.drop (xs.idxOf a) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h:x=a
    · subst x;simp
    · simp [h,ih]

private def after : Op (ℕ×List ℕ) (List ℕ) :=
  let double:=snd.comp twice
  let rank:=(fst.pair double).comp (idx injectNat)
  ((rank.add (konst 1)).pair double).comp drop

def next : Op (ℕ×List ℕ) ℕ :=
  Op.test injectNat (after.comp LayoutCode.length) (konst 0) fst (after.comp (hd 0))

theorem next_value (a : ℕ) (xs : List ℕ) : next.val (a,xs)=nextTo xs a := by
  let ds:=xs++xs
  have h : next.val (a,xs)=if (ds.drop (ds.idxOf a+1)).length=0 then a else (ds.drop (ds.idxOf a+1)).headD 0 :=rfl
  rw [h,nextTo,skipped]
  change _=((ds.drop (ds.idxOf a))[1]?).getD a
  rw [List.getElem?_drop]
  generalize ds.idxOf a+1=i
  rw [show ds[i]?=(ds.drop i).head? by simp]
  cases ds.drop i <;> rfl

def ns : Op (Rotation×ℕ) (List ℕ) := (snd.pair fst).comp (lookup injectNat [])

def forward : Op (Rotation×Arc) Arc :=
  let neighbours:=(fst.pair snd.R).comp ns
  snd.R.pair ((snd.L.pair neighbours).comp next)

def backward : Op (Rotation×Arc) Arc :=
  let neighbours:=((fst.pair snd.L).comp ns).comp rev
  ((snd.R.pair neighbours).comp next).pair snd.L

theorem forward_value (rs : Rotation) (p : Arc) : forward.val (rs,p)=(p.2,nextTo ((rs.lookup p.2).getD []) p.1) :=
  congrArg (p.2,·) (next_value ..)
theorem backward_value (rs : Rotation) (p : Arc) : backward.val (rs,p)=(nextTo ((rs.lookup p.1).getD []).reverse p.2,p.1) :=
  congrArg (·,p.1) (next_value ..)

end MostLikelyDelaunay.LayoutFaces
