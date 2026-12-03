-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.FiniteReader
import MostLikelyDelaunay.GraphWitness

namespace MostLikelyDelaunay.RandomizedBridge
open WordKernel WordMachine MachineModel
open ClassesEncoding OneCallDecision

def mapped (f : MapCode) (x : Word) : Input := ((basis.toGraph f).run x).val

def sites (i : GraphCode) (a : Input) := (packet i.constants i.degree a).val.1

def query (i : GraphCode) (a : Input) := CompletionBudget.tape (sites i a)

def seedBits (i : GraphCode) (a : Input) := i.algorithm.randClock.atN (query i a).length

def verifyWord (i : GraphCode) (a : Input) (reply : Word) :=
  (decideReply a.1.raw a.2 (packet i.constants i.degree a).val.2
    (FaceWire.decode reply).val).val

def answer (f : MapCode) (i : GraphCode) (x r : Word) :=
  let a:=mapped f x
  verifyWord i a (execute i.algorithm.machine (query i a) (r.take (seedBits i a))).val

theorem invalid_reply (i : GraphCode) (a : Input) (w : Word)
    (h : (FaceWire.decode w).val=none) : verifyWord i a w=false := by
  simp only [verifyWord,h,decideReply]

theorem bits_exact (f : MapCode) (i : GraphCode) (x : Word) :
    (FiniteReader.graphTrial f i).bits x=seedBits i (mapped f x) := by
  unfold seedBits query
  rw [CompletionBudget.tape_length]
  rfl

theorem run_exact (f : MapCode) (i : GraphCode) (x r : Word)
    (len : (FiniteReader.graphTrial f i).bits x≤r.length) :
    CoinAllowance.usePrefix (FiniteReader.graphTrial f i) x r=answer f i x r := by
  let a:=mapped f x
  let n:=(FiniteReader.graphTrial f i).bits x
  let t:FairCoins.Tape r.length:=fun j=>r[j]
  have word : List.ofFn t=r := by apply List.ext_getElem <;> simp [t]
  have first : List.ofFn (CoinAllowance.firstBits len t)=r.take (seedBits i a) := by
    rw [CoinAllowance.firstBits_word,word,bits_exact]
  unfold CoinAllowance.usePrefix
  rw [dite_eq_left len]
  change (decideReply a.1.raw a.2 (packet i.constants i.degree a).val.2
    (((Coded.solver i.algorithm).execute (sites i a) (List.ofFn (CoinAllowance.firstBits len t))).val)).val=_
  rw [Coded.output_val,first]
  rfl

theorem compiled_trial (f : MapCode) (i : GraphCode) (p : Machine)
    (hw : ∀ x r,seedBits i (mapped f x)≤r.length →
      (execute p x r).val.headD false=answer f i x r) :
    ∃ q : WordCode,ClassesNative.SameTrials (FiniteReader.graphTrial f i) (wordKernel q) := by
  obtain ⟨b,cap⟩:=CoinAllowance.coin_majorant (FiniteReader.graphTrial f i)
  refine ⟨⟨p,b⟩,CoinAllowance.same_trials _ _ cap ?_⟩
  intro x r hr
  have enough : (FiniteReader.graphTrial f i).bits x≤r.length:=(cap x).trans_eq hr.symm
  exact (hw x r (bits_exact f i x ▸ enough)).trans (run_exact f i x r enough).symm

end MostLikelyDelaunay.RandomizedBridge
