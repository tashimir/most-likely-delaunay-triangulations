-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.CellFresh
import MostLikelyDelaunay.LayoutFrameTools
import MostLikelyDelaunay.FaceCostLists

namespace MostLikelyDelaunay.BoxLists
open WordMachine LayoutCode LayoutLists BinaryOps
variable {α β γ δ : Type} [Rep α] [Rep β] [Rep γ] [Rep δ]

def compose (b : Op β γ) (a : Op α β) := a.comp b
def pair (a : Op α β) (b : Op α γ) := a.pair b
def left (a : Op α (β×γ)) := a.L
def right (a : Op α (β×γ)) := a.R
def constC (c : β) : Op α β := konst c
def fstC : Op (α×β) α := fst
def sndC : Op (α×β) β := snd
def thenPair (a : Op α β) (b : Op (α×β) γ) := (var.pair a).comp b
def mapWith (a : Op α (List β)) (b : Op (α×β) γ) := (var.pair a).comp b.mapE
def consC (a : Op α β) (b : Op α (List β)) := (a.pair b).comp cons
def singletonC (a : Op α β) := consC a (konst [])
def appendC : Op (List α×List α) (List α) := app
def concatC : Op (List (List α)) (List α) :=
  ⟨List.flatten,(((konst (0:ℕ)).pair var).comp ((snd : Op (ℕ×List α) (List α)).flatE)).tm,
    fun xs=>by rw [(((konst (0:ℕ)).pair var).comp ((snd : Op (ℕ×List α) (List α)).flatE)).run]
               change enc (xs.flatMap id)=enc xs.flatten
               simp [List.flatMap_def]⟩
def allPairs (xs : Op α (List β)) (ys : Op α (List γ)) : Op α (List (β×γ)) :=
  (ys.pair xs).comp (((snd.pair fst).comp ((var : Op (β×γ) (β×γ)).mapE)).flatE)
def ifC (p : Op α Bool) (a b : Op α β) := branch p a b
def boolAnd (a b : Op α Bool) : Op α Bool :=
  ⟨fun x=>a.val x && b.val x,(branch a b (konst false)).tm,fun x=>by
    rw [(branch a b (konst false)).run];change enc (if a.val x then b.val x else false)=_
    cases a.val x <;> rfl⟩
def allC : Op (List Bool) Bool :=
  let m:=CellFresh.allOn var snd
  ⟨fun xs=>xs.all id,m.tm,fun xs=>by
    rw [m.run];apply congrArg enc;apply Bool.eq_iff_iff.mpr
    rw [CellFresh.allOn_iff,List.all_eq_true];rfl⟩

instance [Rep σ] : Rep (Option σ) := ⟨fun x=>enc x.toList⟩
private def tagMatch (p : Op (α×β) Bool) : Op (α×β) (List β) :=
  branch p (singletonC snd) (konst [])
private def firstAccepted (xs : Op α (List β)) (p : Op (α×β) Bool) : Op α (List β) :=
  ((var.pair xs).comp (tagMatch p).flatE).comp LayoutFrameTools.headOpt
omit [Rep β] in
private theorem first_val (ys : List β) (f : β→Bool) :
    (ys.flatMap (fun y=>if f y then [y] else [])).head?.toList=(ys.find? f).toList := by
  induction ys with
  | nil=>rfl
  | cons y ys ih=>cases h:f y <;> simp_all

def findWith (xs : Op α (List β)) (p : Op (α×β) Bool) : Op α (Option β) where
  val x:=(((xs.val x).map (fun b=>(p.val (x,b),b))).find? Prod.fst).map Prod.snd
  tm:=(firstAccepted xs p).tm
  run x:=by
    rw [(firstAccepted xs p).run]
    change enc (LayoutFrameTools.headOpt.val ((xs.val x).flatMap (fun b=>if p.val (x,b) then [b] else [])))=_
    rw [LayoutFrameTools.headOpt_value,first_val]
    exact congrArg (fun o : Option β=>enc o.toList) (FaceCost.Code.tagged_find (xs.val x) (fun b=>p.val (x,b))).symm

def optionList : Op (Option β) (List β) :=
  ⟨Option.toList,BuildCircuit.input.machine,fun x=>BuildCircuit.input.correct (enc x)⟩
def optionC [Inhabited β] (o : Op α (Option β)) (n : Op α γ) (s : Op (α×β) γ) : Op α γ :=
  let l:=o.comp optionList
  let brancher:=Op.test injectNat (l.comp length) (konst 0) n ((var.pair (l.comp (LayoutIndex.hd default))).comp s)
  ⟨fun x=>match o.val x with | none=>n.val x | some y=>s.val (x,y),brancher.tm, fun x=>by
    rw [brancher.run]
    change enc (if (o.val x).toList.length=0 then _ else s.val (x,(o.val x).toList.headD default))=_
    cases e:o.val x <;> rfl⟩

end MostLikelyDelaunay.BoxLists
