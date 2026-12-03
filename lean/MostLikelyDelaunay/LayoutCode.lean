-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.BuildCircuit
import MostLikelyDelaunay.CutLookup
import MostLikelyDelaunay.RootRange

namespace MostLikelyDelaunay.LayoutCode
open WordMachine CompilePair CompileLists
open CompileUnary (tally flag)
open Fold (thenDo side halves call invoke)

class Rep (α : Type) where
  enc : α → Word
export Rep (enc)
instance : Rep ℕ := ⟨tally⟩
instance : Rep Bool := ⟨flag⟩
instance [Rep α] [Rep β] : Rep (α×β) := ⟨fun p=>pairWord (enc p.1) (enc p.2)⟩
instance [Rep α] : Rep (List α) := ⟨pack enc⟩

structure Op (α β : Type) [Rep α] [Rep β] where
  val : α → β
  tm : Machine
  run : ∀ x,(execute tm (enc x) []).val=enc (val x)

variable {α β γ δ : Type} [Rep α] [Rep β] [Rep γ] [Rep δ]

def var : Op α α := ⟨id,BuildCircuit.input.machine,
  fun x=>BuildCircuit.input.correct (enc x)⟩
def konst (x : β) : Op α β := ⟨fun _=>x,EmptyMachine.fixed (enc x),fun _=>EmptyMachine.fixed_ok ..⟩
def Op.comp (x : Op α β) (y : Op β γ) : Op α γ where
  val a:=y.val (x.val a)
  tm:=thenDo x.tm y.tm
  run a:=by rw [thenDo,Compose.exact_result,x.run,y.run]

def Op.pair (x : Op α β) (y : Op α γ) : Op α (β×γ) where
  val a:=(x.val a,y.val a)
  tm:=PrecisionWords.mk x.tm y.tm
  run a:=by rw [PrecisionWords.mk_ok,x.run,y.run];rfl

def fst : Op (α×β) α := ⟨Prod.fst,side true,fun x=>halves true (enc x.1) (enc x.2)⟩
def snd : Op (α×β) β := ⟨Prod.snd,side false,fun x=>halves false (enc x.1) (enc x.2)⟩
abbrev Op.L (x : Op α (β×γ)) := x.comp fst
abbrev Op.R (x : Op α (β×γ)) := x.comp snd

theorem injectNat : Function.Injective (@enc ℕ _) := by
  intro i j h
  change tally i = tally j at h
  simpa only [tally,List.length_replicate] using congrArg List.length h

def Op.test [DecidableEq β] (inj : Function.Injective (@enc β _)) (x y : Op α β) (p q : Op α γ) :
    Op α γ where
  val a:=if x.val a=y.val a then p.val a else q.val a
  tm:=CompileSelect.choose (call x.tm y.tm ForestEquality.machine) p.tm q.tm
  run a:=by
    have h:(execute (call x.tm y.tm ForestEquality.machine) (enc a) []).val=
        flag (decide (x.val a=y.val a)) := by simp only [invoke,x.run,y.run,ForestEquality.exact_eq,inj.eq_iff]
    rw [CompileSelect.selected _ _ _ _ _ h,p.run,q.run]
    split <;> simp_all

def Op.mapE (p : Op (α×β) γ) : Op (α×List β) (List γ) :=
  ⟨fun x=>x.2.map (fun i=>p.val (x.1,i)),MapEnv.machine p.tm,
    fun x=>MapEnv.exact_map enc enc enc (fun e i=>p.val (e,i)) p.tm (fun e i=>p.run (e,i)) x.1 x.2⟩

def Op.flatE (p : Op (α×β) (List γ)) : Op (α×List β) (List γ) :=
  ⟨fun x=>x.2.flatMap (fun i=>p.val (x.1,i)),CutMap.machine p.tm,
    fun x=>CutMap.exact_flatMap enc enc enc (fun e i=>p.val (e,i)) p.tm (fun e i=>p.run (e,i)) x.1 x.2⟩

def rev : Op (List α) (List α) := ⟨List.reverse,FoldReverse.machine,fun xs=>FoldReverse.exact_reverse enc xs⟩
def length : Op (List α) ℕ := ⟨List.length,GraphScan.machine Fold.sizePass,fun xs=>Fold.count enc xs⟩

def lookup [DecidableEq α] (inj : Function.Injective (@enc α _)) (fallback : β) :
    Op (α × List (α × β)) β :=
  ⟨fun x=>(x.2.lookup x.1).getD fallback,CutLookup.machine (enc fallback),
    fun x=>CutLookup.exact_lookup enc inj enc x.1 x.2 fallback⟩

def cons : Op (α×List α) (List α) := ⟨fun x=>x.1::x.2,BuildCircuit.input.machine,
  fun x=>BuildCircuit.input.correct (enc x)⟩

def Op.add (x y : Op α ℕ) : Op α ℕ where
  val a:=x.val a+y.val a
  tm:=PrecisionWords.cat x.tm y.tm
  run a:=by rw [PrecisionWords.cat_ok,x.run,y.run]; exact (List.replicate_add ..).symm

end MostLikelyDelaunay.LayoutCode
